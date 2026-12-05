"""Freshly compile and audit the actual-remainder supplement.

Requires Python 3.9+, Lean 4.35.0 and the already-built pinned baseline.
The thirteen declared owning modules and their checked-in TypeIIDefects and
Fractional dependency closure are rebuilt in a new isolated directory.
Normal legacy imports expose private/generated declarations for a complete
owning-module audit. This verifies conditional reductions, not their open
analytic price/remainder hypotheses or an unconditional Goldbach proof.

The checked-in Type II verifier supplies shared path, source-lexer, artifact
and subprocess infrastructure. Its bytes are guarded along with this script.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SHARED_PATH = ROOT.parent.parent / "typeii-defects-20261205/lean/verify_typeii.py"
_shared_loaded_sha256 = hashlib.sha256(SHARED_PATH.read_bytes()).hexdigest()
sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location("_remainder_shared_verifier", SHARED_PATH)
if _spec is None or _spec.loader is None:
    raise RuntimeError("The checked-in Type II verifier infrastructure is missing.")
shared = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(shared)
if hashlib.sha256(SHARED_PATH.read_bytes()).hexdigest() != _shared_loaded_sha256:
    raise RuntimeError("Shared verifier infrastructure changed while being loaded.")
VerificationError = shared.VerificationError
sha, digest, now = shared.sha, shared.digest, shared.now
ALLOWED, AUDIT_IMPORTS = shared.ALLOWED, shared.AUDIT_IMPORTS
TOOLCHAIN, MATHLIB, BASE_COUNT = shared.TOOLCHAIN, shared.MATHLIB, shared.BASE_COUNT

OWNED_MODULES = {
    "SourceHeightSharp", "SourceRankCaps", "TypeIIHeightSharp", "RankTaggedTypeII",
    "SourceRoughEight", "SmallPrimeCompression", "CentralHighMoment", "SupportInteriorFinite",
    "RemainderClosure.NativeResidualClosure", "RemainderClosure.SharpenedMass",
    "RemainderClosure.ActualSixPayments", "RemainderClosure.BudgetConstants",
    "RemainderClosure.SixPaymentClosure",
}
REQUIRED_TERMINALS = {
    "native_closure": "GoldbachChowla.RemainderClosure.goldbach_of_native_residual_upper",
    "actual_sharpened_mass": "GoldbachChowla.RemainderClosure.actual_lean_mass_lower",
    "lean_mass_budget": "GoldbachChowla.RemainderClosure.goldbach_of_1113_residual",
    "paper_mass_budget": "GoldbachChowla.RemainderClosure.goldbach_of_1159_residual",
    "lean_mass_augmented": "GoldbachChowla.RemainderClosure.goldbach_of_0498_augmented_residual",
    "paper_mass_augmented": "GoldbachChowla.RemainderClosure.goldbach_of_0544_augmented_residual",
    "actual_six_split": "GoldbachChowla.RemainderClosure.actualCore_eq_sixRemainder_add_paid",
    "literal_head_bridge": "GoldbachChowla.RemainderClosure.actualCore_eq_partnerSum_add_center",
    "six_price_sum": "GoldbachChowla.RemainderClosure.six_price_total",
    "actual_six_1113": "GoldbachChowla.RemainderClosure.goldbach_of_actual_six_remainder_1113",
    "actual_six_1159": "GoldbachChowla.RemainderClosure.goldbach_of_actual_six_remainder_1159",
    "actual_after_0498": "GoldbachChowla.RemainderClosure.goldbach_of_actual_after_0498",
    "actual_after_0544": "GoldbachChowla.RemainderClosure.goldbach_of_actual_after_0544",
    "literal_F5F6_0498": "GoldbachChowla.RemainderClosure.goldbach_of_actual_F5F6_remainder_0498",
    "literal_F5F6_0544": "GoldbachChowla.RemainderClosure.goldbach_of_actual_F5F6_remainder_0544",
    "literal_F5F6_D3strip_0233": "GoldbachChowla.RemainderClosure.goldbach_of_actual_F5F6_D3strip_0233",
    "literal_F5F6_D3strip_0279": "GoldbachChowla.RemainderClosure.goldbach_of_actual_F5F6_D3strip_0279",
    "finite_initial_interval_interface": "GoldbachChowla.RemainderClosure.goldbach_all_of_eventual_and_finite",
}
SCOPE = ("Thirteen owning modules: conditional native and actual-six-payment remainder "
         "closures, sharpened actual mass, source height/roughness and finite support, "
         "compression and moment bridges. Analytic payment prices, stronger paper mass "
         "and whole-remainder bounds remain explicit hypotheses; no unconditional Goldbach proof.")


def group(module):
    if module in OWNED_MODULES:
        return "supplement"
    for name in ("TypeIIDefects", "Fractional"):
        if shared.in_namespace(module, name):
            return name
    if shared.in_namespace(module, "RemainderClosure"):
        raise VerificationError("Unexpected owning module: " + module)
    return None


def own_sources(root):
    result = {m: root / Path(*m.split(".")).with_suffix(".lean") for m in sorted(OWNED_MODULES)}
    missing = [m for m, p in result.items() if not p.is_file()]
    if missing:
        raise VerificationError("Missing owning sources: " + ", ".join(missing))
    discovered = list(root.glob("*.lean")) + list((root / "RemainderClosure").rglob("*.lean"))
    extra = set(discovered) - set(result.values())
    if extra:
        raise VerificationError("Unexpected supplementary sources: " + ", ".join(p.name for p in extra))
    return result


def own_snapshot(root):
    files = list(own_sources(root).values()) + [root / "lean-toolchain", root / "verify_remainder.py"]
    return {p.relative_to(root).as_posix(): sha(p) for p in sorted(files)}


def source_closure(root, dependency_roots):
    sources = own_sources(root)
    roots = {m: root for m in sources}
    code, imports, parsed_hashes = {}, {}, {}
    pending = sorted(sources)
    while pending:
        module = pending.pop()
        if module in code:
            continue
        raw = sources[module].read_bytes()
        parsed_hashes[module] = hashlib.sha256(raw).hexdigest()
        code[module] = shared.lean_code(raw.decode("utf-8-sig"))
        if re.search(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+all\b", code[module]):
            raise VerificationError("Only normal imports are allowed: " + module)
        imports[module] = shared.source_imports(code[module])
        for dep in imports[module]:
            owner = group(dep)
            if owner is None:
                continue
            if dep not in sources:
                source_root = root if owner == "supplement" else dependency_roots[owner]
                path = source_root / Path(*dep.split(".")).with_suffix(".lean")
                if not path.is_file():
                    raise VerificationError("Missing fresh dependency source: " + dep)
                sources[dep], roots[dep] = path, source_root
            if dep not in code:
                pending.append(dep)
    return sources, roots, code, imports, parsed_hashes


def dependency_snapshot(root, sources, owner):
    paths = [p for m, p in sources.items() if group(m) == owner]
    if paths:
        paths.append(root / "lean-toolchain")
    return {p.relative_to(root).as_posix(): sha(p) for p in sorted(paths)}


def compile_order(sources, imports):
    order, active, done = [], set(), set()
    def visit(module):
        if module in done:
            return
        if module in active:
            raise VerificationError("Cyclic fresh import: " + module)
        active.add(module)
        for dep in imports[module]:
            if group(dep) is not None:
                if dep not in sources:
                    raise VerificationError("Missing fresh import: " + dep)
                visit(dep)
        active.remove(module)
        done.add(module)
        order.append(module)
    for module in sorted(sources):
        visit(module)
    return order


def audit_probe(modules, code):
    probe = shared.audit_probe(modules, code)
    old_filter = "    unless (`TypeIIDefects).isPrefixOf modName do return roots"
    if probe.count(old_filter) != 1:
        raise VerificationError("Shared audit ownership filter changed; review this verifier.")
    probe = probe.replace(old_filter, "    unless owned.contains modName.toString do return roots")
    marker = "  let roots ← env.constants.foldM"
    if probe.count(marker) != 1:
        raise VerificationError("Shared audit inventory generator changed; review this verifier.")
    probe = probe.replace(marker, "  let owned : List String := " + json.dumps(sorted(OWNED_MODULES)) + "\n" + marker)
    return probe.replace("TYPEII_", "REMAINDER_")


class Verifier(shared.Verifier):
    def __init__(self, root, args):
        super().__init__(root, args)
        self.result = {
            "status": "running", "started_utc": now(), "run_id": self.run_id,
            "scope": SCOPE, "expected_owning_modules": sorted(OWNED_MODULES),
            "conditional_remainder_closure_proved": False,
            "actual_six_payment_interface_proved": False,
            "sharpened_actual_mass_proved": False,
            "analytic_six_prices_proved": False,
            "stronger_paper_mass_proved": False,
            "whole_remainder_budget_proved": False,
            "complete_goldbach_proof": False,
            "supplement_source_recompiled": False,
            "dependency_source_recompiled": False,
            "base_source_recompiled": False,
            "native_base_freshness_verified": False,
            "allowed_axioms": sorted(ALLOWED),
        }

    def snapshots(self, sources):
        return {"public_base": shared.base_snapshot(self.public),
                "built_base": shared.base_snapshot(self.base),
                "supplement": own_snapshot(self.root),
                "verifier_infrastructure": {"verify_typeii.py": sha(SHARED_PATH)},
                **{owner: dependency_snapshot(path, sources, owner)
                   for owner, path in self.dependency_roots.items()}}

    def verify(self):
        self.public = shared.discover_public_base(self.root)
        self.base = Path(self.args.base).expanduser().resolve() if self.args.base else self.public
        if not shared.looks_like_base(self.base):
            raise VerificationError("--base must name an already-built pinned base lean/ project.")
        self.lean = shared.executable(self.args.lean_bin, "lean", "Lean")
        self.lake = shared.executable(self.args.lake_bin,
            self.lean.parent / ("lake.exe" if os.name == "nt" else "lake"), "Lake")
        self.dependency_roots = {
            "TypeIIDefects": (self.root.parent.parent / "typeii-defects-20261205/lean").resolve(),
            "Fractional": (self.root.parent.parent / "fractional-marking-20261204/lean").resolve(),
        }
        for owner, path in self.dependency_roots.items():
            if not (path / owner).is_dir():
                raise VerificationError("Missing checked-in dependency source tree: " + owner)
        build_parent = Path(self.args.build_dir).expanduser().resolve() if self.args.build_dir else self.root / "build"
        protected = [self.base / ".lake", self.base / "GoldbachChowla", self.base / "ErdosStraus",
                     self.public / "GoldbachChowla", self.public / "ErdosStraus", self.root / "RemainderClosure"]
        protected += [path / owner for owner, path in self.dependency_roots.items()]
        if build_parent in [self.root, self.base, self.public, *self.dependency_roots.values()] or any(
                shared.beneath(build_parent, p) for p in protected):
            raise VerificationError("--build-dir must not overlap source or base library directories.")
        self.build = build_parent / ("verify-" + self.run_id)
        self.build.mkdir(parents=True, exist_ok=False)
        self.replacements += [(self.public, "public-base"), (self.base, "base"),
                              (self.build, "supplement-build"), (self.lean.parent, "toolchain/bin"),
                              (self.lake.parent, "lake-bin")]
        self.replacements += [(path, owner.lower() + "-dependency/lean") for owner, path in self.dependency_roots.items()]
        for project in [self.root, self.public, self.base, *self.dependency_roots.values()]:
            if (project / "lean-toolchain").read_text(encoding="utf-8-sig").strip() != TOOLCHAIN:
                raise VerificationError("A lean-toolchain file differs from " + TOOLCHAIN)
        public_names = {p.relative_to(self.public).as_posix() for p in shared.owned_base_sources(self.public)}
        base_names = {p.relative_to(self.base).as_posix() for p in shared.owned_base_sources(self.base)}
        if len(public_names) != BASE_COUNT or base_names != public_names:
            raise VerificationError("Public and built base must have the same 430 Lean sources.")
        different = [n for n in sorted(public_names) if (self.public / n).read_bytes() != (self.base / n).read_bytes()]
        if different:
            raise VerificationError("Built baseline differs from public source bytes: " + ", ".join(different))
        self.sources, self.source_roots, code, imports, parsed = source_closure(self.root, self.dependency_roots)
        self.guards = self.snapshots(self.sources)
        if self.guards["verifier_infrastructure"]["verify_typeii.py"] != _shared_loaded_sha256:
            raise VerificationError("Shared verifier infrastructure changed after being loaded.")
        for module, path in self.sources.items():
            if parsed[module] != self.guards[group(module)][path.relative_to(self.source_roots[module]).as_posix()]:
                raise VerificationError("Source changed during dependency discovery: " + module)
        self.result["source_sha256_before"] = self.guards
        self.result["source_snapshot_sha256_before"] = digest(self.guards)
        self.result["base_source_comparison"] = {"checked_count": BASE_COUNT,
            "byte_for_byte_equal": True, "same_directory": self.base == self.public}
        self.manifest = json.loads((self.base / "lake-manifest.json").read_text(encoding="utf-8-sig"))
        public_lock = json.loads((self.public / "lake-manifest.json").read_text(encoding="utf-8-sig"))
        for lock in (self.manifest, public_lock):
            if next((p.get("rev") for p in lock.get("packages", []) if p.get("name") == "mathlib"), None) != MATHLIB:
                raise VerificationError("Both manifests must pin Mathlib " + MATHLIB)
        pins = lambda lock: {p["name"]: (p.get("type"), p.get("rev")) for p in lock["packages"]}
        if pins(self.manifest) != pins(public_lock):
            raise VerificationError("Public and built dependency pins differ.")
        self.result["mathlib_revision"] = MATHLIB
        self.native_env = dict(os.environ)
        self.native_env.pop("LEAN_PATH", None)
        self.native_env.pop("LEAN_SRC_PATH", None)
        self.native_env["PATH"] = str(self.lean.parent) + os.pathsep + self.native_env.get("PATH", "")
        version = self.run([self.lean, "--version"], self.root, self.native_env, "lean-version.log", "Lean version query failed.").strip()
        if not re.search(r"\(version 4\.35\.0(?:,|\))", version):
            raise VerificationError("Exactly release Lean 4.35.0 is required.")
        self.result["lean_version"] = version
        self.result["tool_sha256_before"] = {"lean": sha(self.lean), "lake": sha(self.lake)}
        prefix = Path(self.run([self.lean, "--print-prefix"], self.root, self.native_env,
            "lean-prefix.log", "Lean prefix query failed.").strip()).resolve()
        builtin = prefix / "lib/lean"
        if not builtin.is_dir():
            raise VerificationError("The selected Lean builtin library is missing.")
        self.replacements.append((prefix, "toolchain"))
        (self.logs / "lean-prefix.log").write_text("toolchain\n", encoding="utf-8")
        self.commands[-1]["log_sha256"] = sha(self.logs / "lean-prefix.log")
        self.result["dependency_checks_before"] = self.dependencies("before")
        self.run([self.lake, "--no-ansi", "--no-build", "--rehash", "--no-cache", "build", "GoldbachChowla"],
            self.base, self.native_env, "native-base-freshness.log", "Pinned baseline has missing/stale artifacts.")
        self.result["native_base_freshness_verified"] = True
        base_lib = self.base / ".lake/build/lib/lean"
        if not base_lib.is_dir():
            raise VerificationError("The built baseline library is missing.")
        package_libs = [p / ".lake/build/lib/lean" for p in sorted((self.base / ".lake/packages").iterdir())
                        if (p / ".lake/build/lib/lean").is_dir()]
        self.libs = [base_lib, *package_libs, builtin]
        self.env = dict(self.native_env)
        self.env["LEAN_PATH"] = os.pathsep.join(map(str, [self.build, *self.libs]))
        static = [{"module": m, "file": self.sources[m].relative_to(self.public.parent).as_posix(),
                   "owner": group(m), "passed": not shared.forbidden_tokens(code[m]),
                   "forbidden_tokens": shared.forbidden_tokens(code[m])} for m in sorted(self.sources)]
        self.result["source_static_checks"] = static
        if any(not row["passed"] for row in static):
            raise VerificationError("A fresh source contains a prohibited proof/execution token.")
        order = compile_order(self.sources, imports)
        owned_order = [m for m in order if group(m) == "supplement"]
        dependency_order = [m for m in order if group(m) != "supplement"]
        if set(owned_order) != OWNED_MODULES:
            raise VerificationError("The owning-module source inventory is incomplete.")
        self.result.update(module_count=len(owned_order), dependency_module_count=len(dependency_order),
            module_compile_order=owned_order, dependency_module_compile_order=dependency_order,
            fresh_module_compile_order=order,
            dependency_module_counts={owner: sum(group(m) == owner for m in order) for owner in self.dependency_roots})
        external_direct = sorted(set(AUDIT_IMPORTS + [m for values in imports.values() for m in values if group(m) is None]))
        probe = self.logs / "external-imports.lean"
        probe.write_text("\n".join(["import " + m for m in external_direct] + ["open Lean Elab Command", "run_cmd do",
            "  let env := ← getEnv", "  for m in env.header.moduleNames do", '    logInfo m!"REMAINDER_EXTERNAL_MODULE {m}"']) + "\n", encoding="utf-8")
        output = self.run([self.lean, "-j1", "--root=" + str(self.supplement), probe], self.root, self.env,
            "external-imports.log", "External import probe failed.")
        ext_modules = sorted(set(re.findall(r"REMAINDER_EXTERNAL_MODULE (\S+)", output)))
        if not ext_modules or not set(external_direct) <= set(ext_modules) or any(group(m) is not None for m in ext_modules):
            raise VerificationError("External import inventory is incomplete or includes fresh namespaces.")
        self.external = {m: self.object(m) for m in ext_modules}
        self.external_before = {m: shared.artifact_hashes(p) for m, p in self.external.items()}
        if any("olean" not in values for values in self.external_before.values()):
            raise VerificationError("An external imported object disappeared.")
        self.result.update(external_import_artifacts_sha256_before=self.external_before,
            external_import_artifact_locations={m: self.label(p) for m, p in self.external.items()},
            external_import_count=len(ext_modules), external_probe_sha256=sha(probe))
        records, dependency_records = [], []
        for module in order:
            src, source_root, owner = self.sources[module], self.source_roots[module], group(module)
            if sha(src) != self.guards[owner][src.relative_to(source_root).as_posix()]:
                raise VerificationError("Source changed before compilation: " + module)
            fingerprints = {}
            for imported in imports[module]:
                obj = self.compiled.get(imported) if group(imported) is not None else self.external.get(imported)
                if obj is None:
                    raise VerificationError("Direct import was not guarded: " + imported)
                fingerprints[imported] = shared.artifact_hashes(obj)
                if fingerprints[imported] != self.compiled_before.get(imported, self.external_before.get(imported)):
                    raise VerificationError("Direct-import artifact changed before " + module)
            obj = self.build / Path(*module.split(".")).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            self.run([self.lean, "-j1", "-o", obj, src.relative_to(source_root).as_posix()], source_root, self.env,
                "modules/" + module + ".log", "Fresh source compilation failed: " + module)
            generated = shared.artifact_hashes(obj)
            required = {"olean"}
            if re.search(r"^\s*module\s*$", code[module], re.M):
                required |= {"olean.server", "olean.private"}
            if not required <= set(generated):
                raise VerificationError("Fresh module artifacts are incomplete: " + module)
            self.compiled[module], self.compiled_before[module] = obj, generated
            record = {"module": module, "owner": owner, "file": src.relative_to(source_root).as_posix(),
                "repository_file": src.relative_to(self.public.parent).as_posix(), "source_root": self.label(source_root),
                "recompiled": True, "reused": False, "source_sha256": sha(src), "artifacts_sha256": generated,
                "direct_import_artifacts_sha256": fingerprints}
            (records if owner == "supplement" else dependency_records).append(record)
            print(json.dumps({"module": module, "status": "recompiled"}), flush=True)
        self.result.update(compiled_modules=records, compiled_dependency_modules=dependency_records,
            supplement_source_recompiled=len(records) == len(OWNED_MODULES),
            dependency_source_recompiled=len(dependency_records) == len(dependency_order))
        audit_file = self.logs / "declaration-audit.lean"
        audit_file.write_text(audit_probe(order, code), encoding="utf-8")
        output = self.run([self.lean, "-j1", "--root=" + str(self.supplement), audit_file], self.root, self.env,
            "declaration-types-and-axioms.log", "Lean declaration audit failed.")
        self.audit(output, order, ext_modules)
        self.result["audit_probe_sha256"] = sha(audit_file)
        self.result["dependency_checks_after"] = self.dependencies("after")
        if self.result["dependency_checks_after"] != self.result["dependency_checks_before"]:
            raise VerificationError("Pinned dependency revisions or cleanliness changed.")

    def audit(self, output, order, ext_modules):
        if "sorryAx" in output or "⋯" in output or "…" in output:
            raise VerificationError("Forbidden axiom or pretty-printer omission in declaration audit.")
        decls = re.findall(r"REMAINDER_ENV_DECL (\S+) (\S+) private=(true|false)", output)
        safety = {n: {"unsafe": u == "true", "partial": p == "true"} for n, u, p in re.findall(
            r"REMAINDER_ENV_SAFETY (\S+) unsafe=(true|false) partial=(true|false)", output)}
        axs = {n: sorted(x.strip() for x in a.split(",") if x.strip())
               for n, a in re.findall(r"REMAINDER_ENV_AXIOMS (\S+) \[([^\]]*)\]", output)}
        types = shared.parse_types(self.portable(output).replace("REMAINDER_ENV_", "TYPEII_ENV_"))
        count = re.search(r"REMAINDER_ENV_COUNT (\d+)", output)
        edges = re.search(r"REMAINDER_ENV_LOGICAL_EDGE_COUNT (\d+)", output)
        union = re.search(r"REMAINDER_ENV_AXIOM_UNION \[([^\]]*)\]", output)
        names = {n for _, n, _ in decls}
        modules_seen = set(re.findall(r"REMAINDER_ENV_MODULE (\S+)", output))
        closure = set(re.findall(r"REMAINDER_ENV_IMPORT (\S+)", output))
        owners_seen = {m for m, _, _ in decls}
        if (not count or not edges or union is None or int(count[1]) == 0
                or int(count[1]) != len(decls) or len(names) != len(decls)
                or names != set(types) or names != set(axs) or names != set(safety)
                or modules_seen != set(order) or closure != set(ext_modules) | set(order)
                or owners_seen != OWNED_MODULES):
            raise VerificationError("Owning-module/declaration/type/import inventory is inconsistent.")
        union_names = sorted(x.strip() for x in union[1].split(",") if x.strip())
        if not set(union_names) <= ALLOWED:
            raise VerificationError("Forbidden axiom in declaration union.")
        inventory = []
        for module, name, private in decls:
            if safety[name]["unsafe"] or safety[name]["partial"] or not set(axs[name]) <= ALLOWED:
                raise VerificationError("Unsafe/partial or forbidden-axiom declaration: " + name)
            inventory.append({"name": name, "module": module, "file": module.replace(".", "/") + ".lean",
                "private": private == "true", "type": types[name], "axioms": axs[name], "safety": safety[name], "passed": True})
        if not set(REQUIRED_TERMINALS.values()) <= names:
            raise VerificationError("A required conditional closure/source terminal is absent.")
        self.result.update(declarations=inventory, required_terminal_names=REQUIRED_TERMINALS,
            conditional_remainder_closure_proved=True, actual_six_payment_interface_proved=True,
            sharpened_actual_mass_proved=True, audited_declaration_count=len(inventory),
            private_declaration_count=sum(row["private"] for row in inventory),
            theorem_count=len(re.findall(r"REMAINDER_ENV_THEOREM (\S+) (\S+)", output)),
            audited_owning_module_counts={m: sum(row["module"] == m for row in inventory) for m in sorted(OWNED_MODULES)},
            logical_kernel_dependency_edges_checked=int(edges[1]), dependency_axiom_union=union_names,
            axiom_check_method="Lean.collectAxioms for every checked declaration owned by the exact thirteen module names, including private/generated declarations; full types printed.",
            safety_check_method="Reject all owned unsafe/partial declarations and unsafe/partial direct kernel type/value dependencies; no runtime-companion exception.")

    def finish(self):
        if self.guards:
            current, _, _, _, _ = source_closure(self.root, self.dependency_roots)
            after = self.snapshots(current)
            self.result.update(source_sha256_after=after, source_unchanged=after == self.guards)
            if after != self.guards:
                raise VerificationError("Guarded source/configuration changed during verification.")
        if self.external_before:
            after = {m: shared.artifact_hashes(p) for m, p in self.external.items()}
            self.result.update(external_import_artifacts_sha256_after=after,
                external_import_artifacts_unchanged=after == self.external_before)
            if after != self.external_before:
                raise VerificationError("An external imported artifact changed.")
        if self.compiled_before:
            after = {m: shared.artifact_hashes(p) for m, p in self.compiled.items()}
            dependency_after = {m: value for m, value in after.items() if group(m) != "supplement"}
            self.result.update(fresh_supplement_artifacts_sha256_after=after,
                fresh_supplement_artifacts_unchanged=after == self.compiled_before,
                fresh_dependency_artifacts_sha256_after=dependency_after,
                fresh_dependency_artifacts_unchanged=dependency_after == {
                    m: value for m, value in self.compiled_before.items() if group(m) != "supplement"})
            if after != self.compiled_before:
                raise VerificationError("Fresh artifacts changed during declaration audit.")
        if hasattr(self, "lean") and hasattr(self, "lake"):
            after = {"lean": sha(self.lean), "lake": sha(self.lake)}
            self.result["tool_sha256_after"] = after
            if after != self.result.get("tool_sha256_before", after):
                raise VerificationError("A selected tool executable changed.")

    def save(self):
        self.result.update(finished_utc=now(), commands=self.commands,
            verification_log_directory=self.logs.relative_to(self.supplement).as_posix())
        self.write_json(self.logs / "result.json", self.result)
        self.write_json(self.verification / "verification.json", self.result)
        source_hashes = {}
        if self.guards:
            repo = self.public.parent
            for name, value in self.guards["supplement"].items():
                source_hashes[(self.root.relative_to(repo) / name).as_posix()] = value
            for owner, path in self.dependency_roots.items():
                for name, value in self.guards[owner].items():
                    source_hashes[(path.relative_to(repo) / name).as_posix()] = value
            source_hashes[SHARED_PATH.relative_to(repo).as_posix()] = self.guards["verifier_infrastructure"]["verify_typeii.py"]
        self.write_json(self.verification / "source_manifest.json", {
            "date": "2026-12-05", "scope": SCOPE, "owning_modules": sorted(OWNED_MODULES),
            "module_count": len(OWNED_MODULES), "dependency_module_count": self.result.get("dependency_module_count"),
            "dependency_module_counts": self.result.get("dependency_module_counts"),
            "source_sha256": source_hashes, "verifier_sha256": sha(self.root / "verify_remainder.py"),
            "source_bytes_preserved_from_verified_snapshot": self.result["status"] == "passed" and self.result.get("source_unchanged") is True,
            "verification_report": "supplements/remainder-closure-20261205/verification/verification.json",
            "lean_version": self.result.get("lean_version"), "mathlib_revision": MATHLIB,
            "compiled_base_source_bytes_match_this_repository": self.result.get("base_source_comparison", {}).get("byte_for_byte_equal", False),
            "whole_remainder_budget_proved": False, "complete_goldbach_proof": False})


def main(argv=None):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="Already-built pinned baseline lean/; default: public repository lean/.")
    parser.add_argument("--lean-bin", help="Lean 4.35.0 executable; default: lean on PATH.")
    parser.add_argument("--lake-bin", help="Lake executable; default: sibling of selected Lean.")
    parser.add_argument("--build-dir", help="Parent for a new isolated build; default: supplement lean/build.")
    args = parser.parse_args(argv)
    verifier, code = Verifier(ROOT, args), 0
    try:
        verifier.verify()
        verifier.finish()
        verifier.result["status"] = "passed"
    except (VerificationError, OSError, subprocess.SubprocessError, ValueError, KeyError) as exc:
        code = 1
        verifier.result.update(status="failed", failure_reason=verifier.portable(str(exc)))
        try:
            verifier.finish()
        except (VerificationError, OSError, ValueError) as guard:
            verifier.result["guard_failure"] = verifier.portable(str(guard))
    finally:
        verifier.save()
    keys = ["status", "scope", "module_count", "dependency_module_count", "dependency_module_counts",
            "supplement_source_recompiled", "dependency_source_recompiled", "native_base_freshness_verified",
            "audited_declaration_count", "private_declaration_count", "theorem_count", "dependency_axiom_union",
            "failure_reason", "guard_failure", "verification_log_directory"]
    print(json.dumps({k: verifier.result[k] for k in keys if k in verifier.result}, ensure_ascii=False, indent=2), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
