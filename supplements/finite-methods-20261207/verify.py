"""Rebuild this package in a temporary tree and check its public proof entry points."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
MODULES = (
    "FiniteFourier",
    "ReflectedLiouville",
    "ShapeMoments",
    "CertificateCore",
    "ShapeCertificates",
    "CongruenceModel",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CERTIFICATE_SIZES = {8, 12, 16, 20}


def run(command, **kwargs):
    result = subprocess.run(
        command, cwd=ROOT, text=True, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs
    )
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def dependency_paths(manifest, packages):
    paths = []
    for entry in manifest["packages"]:
        package = packages / entry["name"]
        revision = run(["git", "-C", str(package), "rev-parse", "HEAD"]).strip()
        if revision != entry["rev"]:
            raise RuntimeError(f"Dependency {entry['name']} must be at {entry['rev']}.")
        library = package / ".lake" / "build" / "lib" / "lean"
        if entry["name"] == "mathlib" and not library.is_dir():
            raise RuntimeError(f"Build or download the Lean cache for {entry['name']} first.")
        if library.is_dir():
            paths.append(library)
    return paths


def check_axioms(report):
    expected = re.findall(r"^#print axioms (\S+)$",
                          (ROOT / "audit/Axioms.lean").read_text(encoding="utf-8"), re.M)
    found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    found += [
        (name, "") for name in re.findall(r"'([^']+)' does not depend on any axioms", report)
    ]
    if len(found) != len(expected) or {name for name, _ in found} != set(expected):
        raise RuntimeError(f"Incomplete or duplicate Lean axiom reports:\n{report}")
    axioms = {name: sorted(filter(None, (x.strip() for x in value.split(","))))
              for name, value in found}
    for theorem, names in axioms.items():
        if set(names) - ALLOWED_AXIOMS:
            raise RuntimeError(f"Unexpected dependencies for {theorem}: {names}")
    return axioms


def source_hashes():
    files = sorted([
        ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json",
        ROOT / "verify.py", ROOT / "audit/Axioms.lean",
        *(ROOT / "lean").rglob("*.lean"), *(ROOT / "certificates").glob("*.py"),
        ROOT / "certificates/parity_lp_results.json",
    ])
    return {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in files}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable")
    parser.add_argument("--package-cache", type=Path, default=ROOT / ".lake/packages",
                        help="Location of the built, pinned Lake dependencies")
    parser.add_argument("--report", type=Path, help="Optional JSON verification record")
    args = parser.parse_args()

    version = run([args.lean, "--version"]).strip()
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if f"version {toolchain.rsplit(':v', 1)[1]}," not in version:
        raise RuntimeError(f"Expected {toolchain}; received {version}.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = dependency_paths(manifest, args.package_cache.resolve())

    external_check = run([sys.executable, "-S", "certificates/parity_lp.py", "--verify-only"])
    matching_data = run([sys.executable, "-S", "certificates/export_lean_data.py", "--check",
                         "lean/FiniteMethods/ShapeCertificates.lean"])

    with tempfile.TemporaryDirectory(prefix="finite-methods-") as temporary:
        build = Path(temporary)
        (build / "FiniteMethods").mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build, *packages])))
        lean = [args.lean, "-j1", "-DwarningAsError=true"]
        sizes = set()
        for name in MODULES:
            source = f"lean/FiniteMethods/{name}.lean"
            output = str(build / "FiniteMethods" / f"{name}.olean")
            text = run([*lean, "--root=lean", "-o", output, source], env=env)
            sizes.update(int(n) for n in re.findall(r"Exact rational certificate T=(\d+) verified", text))
            print(f"Checked {source}", flush=True)
        run([*lean, "--root=lean", "-o", str(build / "FiniteMethods.olean"),
             "lean/FiniteMethods.lean"], env=env)
        axioms = check_axioms(run([*lean, "audit/Axioms.lean"], env=env))

    if sizes != CERTIFICATE_SIZES:
        raise RuntimeError(f"Unexpected Lean certificate sizes: {sorted(sizes)}.")
    evidence = {
        "status": "passed",
        "lean": version,
        "dependencies": {p["name"]: p["rev"] for p in manifest["packages"]},
        "modules": [*MODULES, "FiniteMethods"],
        "axiom_reports": axioms,
        "lean_elaboration_certificate_sizes": sorted(sizes),
        "python_standard_library_exact_check": external_check.strip(),
        "lean_vectors_match_json": matching_data.strip(),
        "sha256": source_hashes(),
    }
    if args.report is not None:
        args.report.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(external_check.strip())
    print(matching_data.strip())
    print(f"Verified {len(axioms)} axiom reports and {len(sizes)} Lean certificate replays.")


if __name__ == "__main__":
    main()
