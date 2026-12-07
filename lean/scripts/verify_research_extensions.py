"""Replay the reflected Goldbach and low-product Lean extensions."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPO = Path(__file__).resolve().parents[2]
CORE = REPO / "lean"
SUPPLEMENTS = REPO / "supplements"
TYPE_II = SUPPLEMENTS / "typeii-defects-20261205/lean"
FRACTIONAL = SUPPLEMENTS / "fractional-marking-20261204/lean"
RANK = SUPPLEMENTS / "remainder-closure-20261205/lean"
LOW = SUPPLEMENTS / "complete-low-product-20261207/lean"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
RANK_MODULES = {"RankTaggedTypeII", "SourceHeightSharp", "SourceRankCaps", "TypeIIHeightSharp"}
CORE_MODULES = {
    "GoldbachChowla", "GoldbachChowla.Analytic.WheelBVNormalization",
    "GoldbachChowla.Assembly.CertifiedMassLedger",
    "GoldbachChowla.Assembly.ReflectedVaughanBII",
    "GoldbachChowla.Assembly.RoughPartnerBudget",
    "GoldbachChowla.Assembly.WeightedReflectionMargin",
}
CORE_AUDITS = {
    "audit.ReflectedVaughanBIIChecks", "audit.RoughPartnerBudgetChecks",
    "audit.WeightedReflectionMarginChecks", "audit.YWindowFormalizationCheck",
    "audit.YWindowMarkedCheck",
}
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public |private )?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)


def digest(data):
    return sha256(data).hexdigest()


def source_paths(root):
    return {"GoldbachChowla.lean", "ErdosStraus.lean"} | {
        p.relative_to(root).as_posix()
        for owner in ("GoldbachChowla", "ErdosStraus")
        for p in (root / owner).rglob("*.lean")
    }


def baseline(base, lean, lake, build):
    expected = source_paths(CORE)
    if source_paths(base) != expected:
        raise ValueError("The built baseline and the checkout must contain the same Lean source paths.")
    for name in sorted(expected | {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}):
        if (base / name).read_bytes() != (CORE / name).read_bytes():
            raise ValueError(f"Baseline source/configuration differs at {name}.")
    packages = base / ".lake/packages"
    manifest = json.loads((base / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    if pins.get("mathlib") != MATHLIB:
        raise ValueError("The Mathlib revision differs from the pinned revision.")
    for name, revision in pins.items():
        actual = subprocess.check_output(
            ["git", "-C", packages / name, "rev-parse", "HEAD"], text=True
        ).strip()
        if actual != revision:
            raise ValueError(f"Dependency {name} is at {actual}, expected {revision}.")
    libraries = [base / ".lake/build/lib/lean"] + [
        packages / name / ".lake/build/lib/lean" for name in sorted(pins)
    ]
    if not libraries[0].is_dir():
        raise ValueError("Build the baseline with Lake before running this verifier.")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["PATH"] = str(Path(lean).resolve().parent) + os.pathsep + env.get("PATH", "")
    check = [lake, "--no-ansi", "--no-build", "--rehash", "--no-cache", "build", "GoldbachChowla"]
    log = build / "baseline-native-freshness.log"
    with log.open("wb") as stream:
        result = subprocess.run(check, cwd=base, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"Native Lake found a stale baseline. See {log}.")
    return [p for p in libraries if p.is_dir()], len(expected)


def audit_result(source, log):
    expected = len(re.findall(r"^#print axioms ", source, re.MULTILINE))
    actual = re.findall(r"depends on axioms:\s*\[([^]]*)\]", log)
    without_axioms = len(re.findall(r"does not depend on any axioms", log))
    if len(actual) + without_axioms != expected:
        raise RuntimeError("The Lean log does not contain every requested axiom report.")
    dependencies = {axiom.strip() for block in actual for axiom in block.split(",")}
    if not dependencies <= FOUNDATIONS:
        raise RuntimeError(f"Unexpected Lean axioms: {sorted(dependencies - FOUNDATIONS)}.")
    return {"theorems": expected, "axioms": sorted(dependencies)}


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=CORE, help="A built byte-identical baseline checkout")
    parser.add_argument("--lean-bin", default="lean", help="Lean 4.35.0 executable")
    parser.add_argument("--lake-bin", help="Lake executable, defaulting to the Lean sibling")
    parser.add_argument("--core-module", action="append", default=[], help="Additional main-library module")
    parser.add_argument("--core-audit", action="append", default=[], help="Additional main-library audit module")
    parser.add_argument("--build-dir", type=Path, required=True, help="Empty directory for the fresh build")
    parser.add_argument("--scope", choices=["core", "low-product", "all"], default="all")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean = shutil.which(args.lean_bin) or args.lean_bin
    lake_sibling = Path(lean).with_name("lake.exe" if os.name == "nt" else "lake")
    lake = args.lake_bin or (str(lake_sibling) if lake_sibling.is_file() else "lake")
    for name in args.core_module + args.core_audit:
        if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name):
            parser.error(f"Invalid Lean module name: {name}")
        if not (CORE / Path(*name.split(".")).with_suffix(".lean")).is_file():
            parser.error(f"Main-library module does not exist: {name}")
    if args.scope == "low-product" and (args.core_module or args.core_audit):
        parser.error("Additional core modules and audits require --scope core or all.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if not re.search(r"\(version 4\.35\.0(?:,|\))", version):
        raise ValueError("Lean 4.35.0 is required.")
    base = args.base.resolve()
    build = args.build_dir.resolve()
    if build.is_relative_to(CORE) or build.is_relative_to(base):
        raise ValueError("The output directory must be separate from the main Lean project and imported libraries.")
    if build.exists() and any(build.iterdir()):
        raise ValueError("Use a fresh directory so no extension object can be reused.")
    build.mkdir(parents=True, exist_ok=True)
    libs, base_count = baseline(base, lean, lake, build)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [build, *libs]))
    core_audits = CORE_AUDITS | set(args.core_audit)
    core_modules = CORE_MODULES | set(args.core_module) | {
        f"GoldbachChowla.Reflection.{p.stem}"
        for p in (CORE / "GoldbachChowla/Reflection").glob("YWindow*.lean")
    }
    prefix_roots = {"TypeIIDefects": TYPE_II, "Fractional": FRACTIONAL, "Paper01": LOW}
    selected = {}
    use_core = args.scope in {"core", "all"}
    use_low = args.scope in {"low-product", "all"}

    def collect(module):
        if module in selected:
            return
        if use_core and (module in core_modules or module in core_audits):
            root = CORE
        elif use_low:
            root = RANK if module in RANK_MODULES else prefix_roots.get(module.split(".")[0])
        else:
            return
        if root is None:
            return
        path = Path(*module.split(".")).with_suffix(".lean")
        data = (root / path).read_bytes()
        imports = IMPORT.findall(data.decode("utf-8-sig"))
        selected[module] = (root, path, data, imports)
        for dependency in imports:
            collect(dependency)

    if use_core:
        for module in sorted(core_modules | core_audits):
            collect(module)
    if use_low:
        for path in (TYPE_II / "TypeIIDefects").glob("*.lean"):
            collect("TypeIIDefects." + path.stem)
        for module in sorted(RANK_MODULES | {"Paper01.Audit"}):
            collect(module)

    # Lean resolves a module namespace in a single search root. Seed unchanged
    # base objects there before compiling fresh modules in that namespace.
    copied_base_objects = 0
    if use_core:
        selected_stems = {str(path.with_suffix("")).replace("\\", "/")
                          for root, path, _, _ in selected.values() if root == CORE}
        object_suffixes = (".olean.private", ".olean.server", ".olean", ".ir.sig", ".ir")
        for original in libs[0].rglob("*"):
            if not original.is_file():
                continue
            rel = original.relative_to(libs[0]).as_posix()
            suffix = next((ext for ext in object_suffixes if rel.endswith(ext)), None)
            if suffix is None or rel[:-len(suffix)] in selected_stems:
                continue
            target = build / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(original, target)
            copied_base_objects += 1

    def compile_module(module):
        root, path, data, _ = selected[module]
        target = build / path.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        command = [lean, "-j1"]
        if module in core_audits or module.startswith("Paper01."):
            command.append("-DwarningAsError=true")
        command.extend(["-o", str(target), path.as_posix()])
        log = build / f"{module}.log"
        with log.open("wb") as stream:
            check = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if check.returncode:
            raise RuntimeError(f"{module} failed. See {log}.")
        if (root / path).read_bytes() != data:
            raise RuntimeError(f"Source changed during compilation: {root / path}")
        result = {"module": module, "source": (root / path).relative_to(REPO).as_posix(),
                  "source_sha256": digest(data), "olean_sha256": digest(target.read_bytes()),
                  "log_sha256": digest(log.read_bytes())}
        if module in core_audits or module == "Paper01.Audit":
            result["audit"] = audit_result(data.decode("utf-8-sig"), log.read_text(encoding="utf-8"))
        print(f"Rebuilt {module}", flush=True)
        return result

    done = set()
    pending = set(selected)
    running = {}
    records = []
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        while pending or running:
            for module in sorted(pending):
                if len(running) == args.jobs:
                    break
                if (set(selected[module][3]) & selected.keys()) <= done:
                    running[executor.submit(compile_module, module)] = module
                    pending.remove(module)
            if not running:
                raise RuntimeError(f"Unresolved dependencies: {sorted(pending)}")
            ready, _ = wait(running, return_when=FIRST_COMPLETED)
            for result in ready:
                records.append(result.result())
                done.add(running.pop(result))
    report = {"status": "passed", "lean_version": version, "mathlib": MATHLIB,
              "baseline_owned_sources_compared": base_count, "native_base_freshness_verified": True,
              "copied_base_objects": copied_base_objects,
              "scope": args.scope,
              "modules": sorted(records, key=lambda x: x["module"])}
    (build / "verification.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
