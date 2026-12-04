"""Rebuild the supplementary Lean graph using an independently built pinned base.

This script writes only supplementary build products and audit records.  It
does not build the base, publish files, or read manuscript/media artifacts.
Python 3.9+ and Lean 4.35.0 are required.  The default source layout is
``verify_fractional.py`` beside ``Fractional/*.lean``.  The base may be the
same ``lean/`` directory or an ancestor repository's ``lean/`` directory.
"""
from pathlib import Path
from datetime import datetime, timezone
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import uuid

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
PINNED_MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
DISPLAYED_TERMINAL = (
    "GoldbachChowla.PublicSupplement.Fractional."
    "actualTripleCost_eventually_le_displayed")
ASYMPTOTIC_TERMINAL = (
    "GoldbachChowla.PublicSupplement.Fractional."
    "actualTripleCost_kappa64_native_bound")


class VerificationError(Exception):
    pass


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def beneath(path, parent):
    return path == parent or parent in path.parents


def looks_like_base(path):
    return ((path / "GoldbachChowla").is_dir()
            and (path / "lean-toolchain").is_file()
            and ((path / "lakefile.toml").is_file()
                 or (path / "lakefile.lean").is_file()))


def discover_base(root):
    """Supports repo/lean and repo/supplements/<name>/lean source layouts."""
    for ancestor in (root, *root.parents):
        for candidate in (ancestor, ancestor / "lean"):
            if looks_like_base(candidate):
                return candidate.resolve()
    raise VerificationError(
        "Could not discover the base Lean project. Pass --base <repo/lean>.")


def resolve_lean(value):
    executable = shutil.which(value or "lean")
    if executable:
        return Path(executable).resolve()
    if value and Path(value).expanduser().is_file():
        return Path(value).expanduser().resolve()
    raise VerificationError(
        "Lean was not found on PATH. Pass --lean-bin <Lean-4.35.0-executable>.")


def lean_code(text):
    """Remove nested comments and string contents while preserving line breaks."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise VerificationError("Unclosed Lean block comment.")
    return "".join(out)


def source_imports(code):
    found = []
    for line in code.splitlines():
        match = re.match(
            r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(.*)$", line)
        if match:
            names = match.group(1).split()
            if names and names[0] == "all":
                names.pop(0)
            for name in names:
                if not re.fullmatch(r"[\w.]+", name):
                    raise VerificationError("Unsupported import syntax: " + line.strip())
                found.append(name)
    return found


def artifacts(obj):
    """Lean 4.35 module parts plus generated IR, when present."""
    candidates = {
        "olean": obj,
        "olean.server": Path(str(obj) + ".server"),
        "olean.private": Path(str(obj) + ".private"),
        "ir": obj.with_suffix(".ir"),
        "ir.sig": obj.with_suffix(".ir.sig"),
    }
    return {kind: path for kind, path in candidates.items() if path.is_file()}


def artifact_hashes(obj):
    return {kind: sha(path) for kind, path in artifacts(obj).items()}


def require_artifacts(obj, is_module, label):
    found = artifacts(obj)
    required = {"olean"}
    if is_module:
        required |= {"olean.server", "olean.private"}
    missing = sorted(required - set(found))
    if missing:
        raise VerificationError(label + " is missing compiler artifacts: " + ", ".join(missing))
    return found


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2), encoding="utf-8")


def main(argv=None):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="Built pinned base project lean/ directory; auto-discovered.")
    parser.add_argument("--lean-bin", help="Lean 4.35.0 executable; defaults to lean on PATH.")
    parser.add_argument("--build-dir", help="Supplementary output directory; default: ./build beside this script.")
    parser.add_argument("--reuse-verified", action="store_true",
                        help="Reuse matching source, compiler, complete artifact and direct-import hashes.")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    parser.add_argument("modules", nargs="*", help="Module basenames; default: every Fractional source.")
    args = parser.parse_args(argv)
    root = Path(__file__).resolve().parent
    folder = root / "Fractional"
    base = Path(args.base).expanduser().resolve() if args.base else discover_base(root)
    lean = resolve_lean(args.lean_bin)
    build = Path(args.build_dir).expanduser().resolve() if args.build_dir else root / "build"
    if not looks_like_base(base):
        raise VerificationError("--base must contain GoldbachChowla/, lean-toolchain and lakefile.")
    toolchain = base / "lean-toolchain"
    if toolchain.read_text(encoding="utf-8").strip() != PINNED_TOOLCHAIN:
        raise VerificationError("Base lean-toolchain must pin " + PINNED_TOOLCHAIN + ".")
    manifest = base / "lake-manifest.json"
    if not manifest.is_file():
        raise VerificationError("The pinned base lake-manifest.json is missing.")
    lock = json.loads(manifest.read_text(encoding="utf-8"))
    mathlib_pin = next((p.get("rev") for p in lock.get("packages", [])
                       if p.get("name") == "mathlib"), None)
    if mathlib_pin != PINNED_MATHLIB:
        raise VerificationError("Base lake-manifest.json must pin Mathlib " + PINNED_MATHLIB + ".")
    if (build == base or beneath(build, base / ".lake")
            or beneath(build, base / "GoldbachChowla")):
        raise VerificationError("--build-dir must not overwrite the base sources or .lake artifacts.")
    sources = {p.stem: p for p in folder.glob("*.lean")}
    if not sources:
        raise VerificationError("No Fractional/*.lean sources found beside this script.")
    guard_paths = sorted((base / "GoldbachChowla").rglob("*.lean"))
    if not guard_paths:
        raise VerificationError("The base GoldbachChowla source guard is empty; refusing verification.")
    base_lib = base / ".lake/build/lib/lean"
    packages = base / ".lake/packages"
    if not base_lib.is_dir() or not next(base_lib.rglob("*.olean"), None):
        raise VerificationError("Base .olean files are missing. Build the pinned base with lake build first.")
    if not packages.is_dir() or not any(packages.iterdir()):
        raise VerificationError("Base dependency directory .lake/packages is missing or empty.")
    package_libs = sorted(p / ".lake/build/lib/lean" for p in packages.iterdir()
                          if (p / ".lake/build/lib/lean").is_dir())
    external_libs = [base_lib, *package_libs]
    code = {name: lean_code(src.read_text(encoding="utf-8")) for name, src in sources.items()}
    imports = {name: source_imports(value) for name, value in code.items()}
    deps = {name: [m.split(".", 1)[1] for m in values if m.startswith("Fractional.")]
            for name, values in imports.items()}
    order, visiting, visited = [], set(), set()

    def visit(name):
        if name in visited:
            return
        if name in visiting:
            raise VerificationError("Cyclic supplementary imports involving Fractional." + name)
        if name not in sources:
            raise VerificationError("Missing supplementary source Fractional/" + name + ".lean")
        visiting.add(name)
        for dependency in deps[name]:
            visit(dependency)
        visiting.remove(name)
        visited.add(name)
        order.append(name)

    for name in args.modules or sorted(sources):
        visit(name.removeprefix("Fractional."))
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *external_libs]))
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    version = subprocess.run([str(lean), "--version"], cwd=root, env=env,
                             capture_output=True, text=True, encoding="utf-8", check=True).stdout.strip()
    if not re.search(r"\(version 4\.35\.0(?:,|\))", version):
        raise VerificationError("Pinned release Lean 4.35.0 is required; found " + version)
    prefix_result = subprocess.run([str(lean), "--print-prefix"], cwd=root, env=env,
                                   capture_output=True, text=True, encoding="utf-8")
    if prefix_result.returncode == 0:
        builtin = Path(prefix_result.stdout.strip()) / "lib/lean"
        if builtin.is_dir():
            external_libs.append(builtin)
    external_objects = {}
    for name in order:
        for module in imports[name]:
            if module.startswith("Fractional."):
                continue
            rel = Path(*module.split(".")).with_suffix(".olean")
            obj = next((lib / rel for lib in external_libs if (lib / rel).is_file()), None)
            if obj is None:
                raise VerificationError(
                    "Missing compiled external import " + module + " required by Fractional."
                    + name + ". Run lake exe cache get and lake build in the pinned base.")
            external_objects[module] = obj
    guard_before = {p.relative_to(base).as_posix(): sha(p) for p in guard_paths}
    context = {
        "base_toolchain_sha256": sha(toolchain),
        "base_lake_manifest_sha256": sha(manifest),
        "mathlib_revision": mathlib_pin,
        "base_source_snapshot_sha256": hashlib.sha256(
            json.dumps(guard_before, sort_keys=True).encode("utf-8")).hexdigest(),
    }
    audit = folder / "audit/rebuild"
    audit.mkdir(parents=True, exist_ok=True)
    build.mkdir(parents=True, exist_ok=True)
    replacements = sorted([(str(root), "<supplement>"), (str(base), "<base>"),
                           (str(build), "<build>"), (str(lean.parent), "<lean-bin>")],
                          key=lambda x: len(x[0]), reverse=True)

    def portable_text(text):
        for actual, token in replacements:
            text = text.replace(actual, token).replace(actual.replace("\\", "/"), token)
        return text

    def import_fingerprint(name):
        result = {}
        for module in imports[name]:
            if module.startswith("Fractional."):
                dependency = module.split(".", 1)[1]
                obj = build / "Fractional" / (dependency + ".olean")
                require_artifacts(obj, bool(re.search(r"^\s*module\s*$", code[dependency], re.M)), module)
            else:
                obj = external_objects[module]
            result[module] = artifact_hashes(obj)
        return result

    def check_module(name):
        src, obj = sources[name], build / "Fractional" / (name + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        is_module = bool(re.search(r"^\s*module\s*$", code[name], re.M))
        fingerprint = import_fingerprint(name)
        forbidden = re.findall(r"\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b", code[name])
        if forbidden:
            return dict(module=name, status="failed", forbidden_source_tokens=forbidden)
        log = audit / (name + ".json")
        previous = json.loads(log.read_text(encoding="utf-8")) if log.is_file() else {}
        present = artifact_hashes(obj)
        complete = "olean" in present and (not is_module or
                   {"olean.server", "olean.private"} <= set(present))
        if (args.reuse_verified and previous.get("status") == "passed" and complete
                and previous.get("source_sha256") == sha(src)
                and previous.get("artifact_sha256") == present
                and previous.get("import_artifacts_sha256") == fingerprint
                and previous.get("dependency_context") == context
                and previous.get("lean_version") == version):
            record = dict(previous, reused_verified=True)
        else:
            before = sha(src)
            pending_dir = build / ".pending" / (name + "." + uuid.uuid4().hex)
            pending_dir.mkdir(parents=True)
            pending = pending_dir / (name + ".olean")
            cmd = [str(lean), "-j1", "-o", str(pending), src.relative_to(root).as_posix()]
            started = time.monotonic()
            run = subprocess.run(cmd, cwd=root, env=env, capture_output=True,
                                 text=True, encoding="utf-8", errors="replace")
            output = run.stdout + run.stderr
            ax = sorted({value.strip() for group in re.findall(
                r"depends on axioms:\s*\[([^\]]*)\]", output)
                for value in group.split(",") if value.strip()})
            forbidden_axioms = sorted(set(ax) - ALLOWED_AXIOMS)
            ok = run.returncode == 0 and not forbidden_axioms and before == sha(src)
            install_error = None
            if ok:
                try:
                    generated = require_artifacts(pending, is_module, "Fractional." + name)
                    for kind, artifact in sorted(generated.items(), key=lambda item: item[0] == "olean"):
                        suffix = artifact.name[len(name):]
                        os.replace(artifact, obj.parent / (name + suffix))
                    pending_dir.rmdir()
                except (OSError, VerificationError) as exc:
                    ok = False
                    install_error = portable_text(str(exc))
            record = dict(module=name, status="passed" if ok else "failed", returncode=run.returncode,
                          checked_utc=datetime.now(timezone.utc).isoformat(), lean_version=version,
                          command=["<lean>", "-j1", "-o", "<temporary-artifacts>/" + name + ".olean",
                                   src.relative_to(root).as_posix()],
                          elapsed_seconds=time.monotonic()-started, source_sha256=sha(src),
                          olean_sha256=sha(obj) if ok else None,
                          artifact_sha256=artifact_hashes(obj) if ok else None,
                          import_olean_sha256={d: fingerprint["Fractional." + d]["olean"] for d in deps[name]},
                          import_artifacts_sha256=fingerprint, dependency_context=context,
                          axioms=ax, forbidden_axioms=forbidden_axioms,
                          stdout=portable_text(run.stdout), stderr=portable_text(run.stderr),
                          printed_declarations=len(re.findall(
                              r"'[^']+' (?:depends on axioms|does not depend on any axioms)", output)))
            if install_error:
                record["artifact_install_error"] = install_error
            write_json(log, record)
        print(json.dumps({key: record[key] for key in ("module", "status", "elapsed_seconds")
                          if key in record}, ensure_ascii=False), flush=True)
        if record["status"] != "passed":
            print(record.get("stdout", "") + record.get("stderr", ""), flush=True)
        return record

    done, remaining, active, results = set(), set(order), {}, {}
    failed = False
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while remaining or active:
            if not failed:
                for name in order:
                    if len(active) >= args.jobs:
                        break
                    if name in remaining and all(d in done for d in deps[name]):
                        remaining.remove(name)
                        active[pool.submit(check_module, name)] = name
            if not active:
                break
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in completed:
                name = active.pop(future)
                try:
                    record = future.result()
                except Exception as exc:
                    record = dict(module=name, status="failed", runner_error=portable_text(repr(exc)))
                    print(json.dumps(record, ensure_ascii=False), flush=True)
                results[name] = record
                if record["status"] == "passed":
                    done.add(name)
                else:
                    failed = True
    records = [results[name] for name in order if name in results]
    failed = failed or len(done) != len(order)
    guard_after = {p.relative_to(base).as_posix(): sha(p)
                   for p in sorted((base / "GoldbachChowla").rglob("*.lean"))}

    def terminal_checked(module, declaration):
        result = results.get(module, {})
        return (result.get("status") == "passed" and declaration in result.get("stdout", "")
                and not result.get("forbidden_axioms"))

    displayed = terminal_checked("ActualCostFinal", DISPLAYED_TERMINAL)
    asymptotic = terminal_checked("ActualCostAsymptotic", ASYMPTOTIC_TERMINAL)
    summary = dict(checked_utc=datetime.now(timezone.utc).isoformat(), lean_version=version,
                   status="passed" if not failed and guard_before == guard_after else "failed",
                   module_count=len(records), requested_module_count=len(order), modules=records,
                   axiom_allowlist=sorted(ALLOWED_AXIOMS), base_source_count=len(guard_paths),
                   base_source_bytes_unchanged=guard_before == guard_after, base_was_rebuilt=False,
                   dependency_context=context,
                   displayed_local_arithmetic_sieve_theorem_formalized=displayed,
                   terminal_theorem=DISPLAYED_TERMINAL if displayed else None,
                   exact_certificate_plus_epsilon_actual_cost_formalized=asymptotic,
                   asymptotic_terminal_theorem=ASYMPTOTIC_TERMINAL if asymptotic else None,
                   complete_reflected_core_formalized=False,
                   scope="Only the explicitly compiled supplementary declarations. Named actual-cost terminals are checked only when included. The complete reflected-core inequality and Goldbach remain open.")
    write_json(folder / "audit/fractional_rebuild_audit.json", summary)
    print(json.dumps({key: value for key, value in summary.items() if key != "modules"},
                     ensure_ascii=False), flush=True)
    return 0 if summary["status"] == "passed" else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (VerificationError, OSError, subprocess.SubprocessError, ValueError) as exc:
        print("Verification setup failed: " + str(exc), file=sys.stderr)
        raise SystemExit(2)
