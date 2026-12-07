"""Always rebuild and audit the TypeIIDefects source and analytic bridges.

Requires Python 3.9+, Lean 4.35.0, and the already-built pinned base.
Only fresh supplementary objects and the required checked-in Fractional
source dependency closure are compiled. Native Lake checks the base without
rebuilding it. This checks the actual fixed-power support and signed-box
theorems, the canonical low-product payout and its dyadic aggregation. It does
not prove the final reflected-core budget or Goldbach's conjecture.
"""
from pathlib import Path
from datetime import datetime, timezone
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

TOOLCHAIN = "leanprover/lean4:v4.35.0"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
BASE_COUNT = 430
OWNER = "TypeIIDefects"
DEPENDENCY_OWNER = "Fractional"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_IMPORTS = ["Lean.Util.CollectAxioms", "Lean.Elab.Command"]
REQUIRED_TERMINALS = {
    "actual_support_count": "GoldbachChowla.TypeIIDefects.actualTypeIISupport_uniform_card",
    "actual_signed_box": "GoldbachChowla.TypeIIDefects.actualSignedTypeIIBox_uniform_main_scale",
    "low_product_bv_error": "GoldbachChowla.TypeIIDefects.actualLowProgressionDefectSum_log_precision",
    "residual_order": "GoldbachChowla.TypeIIDefects.residualTypeIIBox_le_of_original_and_model",
    "canonical_low_product_payout": "GoldbachChowla.TypeIIDefects.actualLowCompleteQuotientBox_log_precision",
    "dyadic_low_product_payout": "GoldbachChowla.TypeIIDefects.actualLowCompleteQuotientDyadic_log_precision",
}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|axioms|constant|constants|"
                       r"native_decide|unsafe|partial|extern|implemented_by)\b")
BQ = chr(96)


class VerificationError(Exception):
    pass


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode("utf-8")).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


def beneath(path, parent):
    return path == parent or parent in path.parents


def looks_like_base(path):
    return ((path / "GoldbachChowla").is_dir() and (path / "ErdosStraus").is_dir()
            and (path / "lean-toolchain").is_file()
            and any((path / x).is_file() for x in ["lakefile.toml", "lakefile.lean"]))


def discover_public_base(root):
    for parent in root.parents:
        path = parent / "lean"
        if path != root and looks_like_base(path):
            return path.resolve()
    raise VerificationError("Public repository lean/ not found above the supplement.")


def executable(value, default, label):
    candidate = value or default
    found = shutil.which(str(candidate))
    if found:
        return Path(found).resolve()
    path = Path(candidate).expanduser()
    if path.is_file():
        return path.resolve()
    raise VerificationError(label + " executable not found.")


def lean_code(text):
    """Strip nested comments and ordinary/raw strings, preserving newlines."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; out.extend("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; out.extend("  "); i += 2
            else:
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; out.extend("  "); i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.extend(" " * (end-i)); i = end
        else:
            raw = re.match(r'r(#+)?"', text[i:]) if text[i] == "r" else None
            if raw and (i == 0 or not (text[i-1].isalnum() or text[i-1] in "_'")):
                closing = '"' + (raw.group(1) or "")
                end = text.find(closing, i + len(raw.group(0)))
                if end < 0:
                    raise VerificationError("Unclosed raw Lean string.")
                end += len(closing)
                out.extend("\n" if c == "\n" else " " for c in text[i:end]); i = end
            elif text[i] == '"':
                out.append(" "); i += 1; closed = False
                while i < len(text):
                    if text[i] == "\\":
                        out.extend(" " * min(2, len(text)-i)); i += 2
                    elif text[i] == '"':
                        out.append(" "); i += 1; closed = True; break
                    else:
                        out.append("\n" if text[i] == "\n" else " "); i += 1
                if not closed:
                    raise VerificationError("Unclosed Lean string.")
            else:
                out.append(text[i]); i += 1
    if depth:
        raise VerificationError("Unclosed Lean block comment.")
    return "".join(out)


def source_imports(code):
    imports = []
    for line in code.splitlines():
        match = re.match(r"^\s*(?:public\s+)?(?:meta\s+)?import[ \t]+(.*)$", line)
        if not match:
            continue
        names = match[1].split()
        if names and names[0] == "all":
            names.pop(0)
        if not names or any(not re.fullmatch(r"[\w.]+", name) for name in names):
            raise VerificationError("Unsupported import syntax: " + line.strip())
        imports += names
    return imports


def forbidden_tokens(code):
    # This diagnostic command does not declare an axiom.  Keep rejecting the
    # plural declaration keyword everywhere else, including on later lines.
    checked = re.sub(r"(?m)^([ \t]*#print[ \t]+)axioms\b", r"\1", code)
    return FORBIDDEN.findall(checked)


def owned_base_sources(base):
    roots = [base / "GoldbachChowla.lean", base / "ErdosStraus.lean"]
    if not all(path.is_file() for path in roots):
        raise VerificationError("Both base root Lean sources are required.")
    return sorted(roots + list((base / "GoldbachChowla").rglob("*.lean"))
                  + list((base / "ErdosStraus").rglob("*.lean")))


def compare_base_sources(public, built):
    """Check source identity for the chosen checkout and report the actual count."""
    public_names = {p.relative_to(public).as_posix() for p in owned_base_sources(public)}
    built_names = {p.relative_to(built).as_posix() for p in owned_base_sources(built)}
    if len(public_names) < BASE_COUNT or built_names != public_names:
        raise VerificationError("Public and built baseline Lean source inventories differ or are incomplete.")
    different = [name for name in sorted(public_names)
                 if (public / name).read_bytes() != (built / name).read_bytes()]
    if different:
        raise VerificationError("Built base source bytes differ from public sources: " + ", ".join(different))
    return len(public_names)


def base_snapshot(base):
    paths = owned_base_sources(base) + [base / "lean-toolchain", base / "lake-manifest.json"]
    paths += [base / x for x in ["lakefile.toml", "lakefile.lean"] if (base / x).is_file()]
    return {p.relative_to(base).as_posix(): sha(p) for p in sorted(paths)}


def own_sources(root):
    paths = list((root / OWNER).rglob("*.lean"))
    if (root / (OWNER+".lean")).is_file():
        paths.append(root / (OWNER+".lean"))
    return {p.relative_to(root).with_suffix("").as_posix().replace("/", "."): p
            for p in sorted(paths)}


def own_snapshot(root):
    paths = list(own_sources(root).values()) + [root / "lean-toolchain", root / "verify_typeii.py"]
    return {p.relative_to(root).as_posix(): sha(p) for p in sorted(paths)}


def in_namespace(module, namespace):
    return module == namespace or module.startswith(namespace+".")


def fresh_namespace(module):
    return in_namespace(module, OWNER) or in_namespace(module, DEPENDENCY_OWNER)


def fresh_source_closure(root, dependency_root, source_hashes=None):
    """All TypeII modules, and only the Fractional sources they require.

    Resolve the source graph without consulting either supplement's cached
    objects.  A missing source in either fresh namespace is an error, rather
    than an invitation to load an old object from another library directory.
    """
    sources = own_sources(root)
    if not sources:
        raise VerificationError("No supplementary TypeIIDefects sources found.")
    roots = {module: root for module in sources}
    code, imports = {}, {}
    pending = sorted(sources)
    while pending:
        module = pending.pop()
        if module in code:
            continue
        source = sources[module]
        raw = source.read_bytes()
        code[module] = lean_code(raw.decode("utf-8-sig"))
        if source_hashes is not None:
            source_hashes[module] = hashlib.sha256(raw).hexdigest()
        imports[module] = source_imports(code[module])
        for dep in imports[module]:
            if not fresh_namespace(dep):
                continue
            if dep not in sources:
                source_root = root if in_namespace(dep, OWNER) else dependency_root
                path = source_root / Path(*dep.split(".")).with_suffix(".lean")
                if not path.is_file():
                    raise VerificationError("Missing fresh supplementary source: "+dep)
                sources[dep], roots[dep] = path, source_root
            if dep not in code:
                pending.append(dep)
    return sources, roots, code, imports


def selected_dependency_snapshot(dependency_root, sources):
    paths = [path for module, path in sources.items()
             if in_namespace(module, DEPENDENCY_OWNER)]
    if paths:
        paths.append(dependency_root / "lean-toolchain")
    return {path.relative_to(dependency_root).as_posix(): sha(path) for path in sorted(paths)}


def check_parsed_source_snapshot(sources, roots, source_hashes, snapshot):
    for module, source in sources.items():
        group = "supplement" if in_namespace(module, OWNER) else "fractional_dependency"
        relative = source.relative_to(roots[module]).as_posix()
        if source_hashes[module] != snapshot[group].get(relative):
            raise VerificationError("Supplementary source changed during source discovery: "+module)


def artifact_hashes(obj):
    paths = {"olean": obj, "olean.server": Path(str(obj)+".server"),
             "olean.private": Path(str(obj)+".private"),
             "ir": obj.with_suffix(".ir"), "ir.sig": obj.with_suffix(".ir.sig")}
    return {kind: sha(path) for kind, path in paths.items() if path.is_file()}


def compile_order(sources, imports):
    order, active, done = [], set(), set()
    def visit(module):
        if module in done:
            return
        if module in active:
            raise VerificationError("Cyclic supplementary import: " + module)
        if module not in sources:
            raise VerificationError("Missing supplementary source: " + module)
        active.add(module)
        for dep in imports[module]:
            if fresh_namespace(dep):
                visit(dep)
        active.remove(module); done.add(module); order.append(module)
    for module in sorted(sources):
        visit(module)
    return order


def audit_probe(modules, code):
    # Keep this probe in legacy mode because the source closure mixes legacy
    # and module-system files. Legacy imports load the full private environment
    # transitively; `import all` is neither necessary nor legal in this mode.
    lines = ["import " + m for m in modules]
    lines += ["import " + m for m in AUDIT_IMPORTS]
    lines += [
        "set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
        "set_option pp.all true", "set_option pp.deepTerms true",
        "set_option pp.maxSteps 100000000", "open Lean Elab Command",
        "run_cmd do", "  let env := (← getEnv).setExporting false",
        "  let expected : List String := " + json.dumps(modules),
        "  for m in expected do",
        "    unless env.header.moduleNames.any (fun n => n.toString == m) do",
        '      throwError "Supplementary module missing from environment: {m}"',
        '    logInfo m!"TYPEII_ENV_MODULE {m}"',
        "  for m in env.header.moduleNames do",
        '    logInfo m!"TYPEII_ENV_IMPORT {m}"',
        "  let roots ← env.constants.foldM (init := (#[] : Array (Name × ConstantInfo))) fun roots name info => do",
        "    let some idx := env.getModuleIdxFor? name | return roots",
        "    let modName := env.header.moduleNames[idx]!",
        "    unless (" + BQ + "TypeIIDefects).isPrefixOf modName do return roots",
        "    return roots.push (name, info)",
        '  if roots.isEmpty then throwError "No supplementary declarations audited"',
        "  let mut union : NameSet := {}", "  let mut logicalEdges : Nat := 0",
        "  for (name, info) in roots do",
        "    if info.isUnsafe || info.isPartial then",
        '      throwError "Unsafe/partial supplementary declaration: {name}"',
        "    let used := info.type.getUsedConstants ++",
        "      (info.value? (allowOpaque := true)).toArray.flatMap Expr.getUsedConstants",
        "    for dep in used do",
        '      let some depInfo := env.find? dep | throwError "Missing kernel dependency {dep} of {name}"',
        "      if depInfo.isUnsafe || depInfo.isPartial then",
        '        throwError "Unsafe/partial direct kernel dependency: {name} -> {dep}"',
        "    logicalEdges := logicalEdges + used.size",
        "    let axs ← collectAxioms name",
        "    let bad := axs.filter (fun a => !([" + ", ".join(BQ+x for x in sorted(ALLOWED)) + "].contains a))",
        '    unless bad.isEmpty do throwError "Disallowed axioms for {name}: {bad}"',
        "    for ax in axs do union := union.insert ax",
        '    let some idx := env.getModuleIdxFor? name | throwError "Missing owner: {name}"',
        "    let modName := env.header.moduleNames[idx]!",
        '    logInfo m!"TYPEII_ENV_DECL {modName} {name} private={isPrivateName name}"',
        '    logInfo m!"TYPEII_ENV_SAFETY {name} unsafe={info.isUnsafe} partial={info.isPartial}"',
        '    logInfo m!"TYPEII_ENV_TYPE_BEGIN {name}"',
        '    logInfo m!"{info.type}"',
        '    logInfo m!"TYPEII_ENV_TYPE_END {name}"',
        '    logInfo m!"TYPEII_ENV_AXIOMS {name} {axs.toList}"',
        "    match info with",
        '    | .thmInfo _ => logInfo m!"TYPEII_ENV_THEOREM {modName} {name}"',
        "    | _ => pure ()",
        '  logInfo m!"TYPEII_ENV_AXIOM_UNION {union.toList}"',
        '  logInfo m!"TYPEII_ENV_LOGICAL_EDGE_COUNT {logicalEdges}"',
        '  logInfo m!"TYPEII_ENV_COUNT {roots.size}"',
    ]
    return "\n".join(lines)+"\n"


def parse_types(output):
    result, active, text = {}, None, []
    for line in output.splitlines():
        begin = re.search(r"TYPEII_ENV_TYPE_BEGIN (\S+)", line)
        end = re.search(r"TYPEII_ENV_TYPE_END (\S+)", line)
        if begin:
            if active is not None or begin[1] in result:
                raise VerificationError("Duplicate or nested full-type block.")
            active, text = begin[1], []
        elif end:
            if active != end[1] or not "\n".join(text).strip():
                raise VerificationError("Unmatched or empty full-type block.")
            result[active] = "\n".join(text).strip(); active, text = None, []
        elif active is not None:
            text.append(re.sub(r"^.*?:\d+:\d+:\s*info:\s?", "", line, count=1))
    if active is not None:
        raise VerificationError("Unclosed full-type block.")
    return result


class Verifier:
    def __init__(self, root, args):
        self.root, self.args, self.supplement = root, args, root.parent
        self.run_id = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")+"-"+uuid.uuid4().hex[:10]
        self.verification = self.supplement / "verification"
        self.logs = self.verification / self.run_id
        self.logs.mkdir(parents=True, exist_ok=False)
        self.replacements = [(root, "supplement/lean"), (root.parent, "supplement")]
        self.commands, self.guards = [], {}
        self.external, self.external_before = {}, {}
        self.compiled, self.compiled_before = {}, {}
        self.result = {
            "status": "running", "started_utc": now(), "run_id": self.run_id,
            "scope": "Actual original-source support and signed-box bounds on fixed-positive-power integer rectangles, canonical low-product payout and its dyadic aggregation; not the final reflected-core budget.",
            "finite_supplement_only": False, "unconditional_support_cardinality_proved": False,
            "signed_single_box_main_scale_proved": False, "low_product_bv_error_bridge_proved": False,
            "complete_low_product_payout_proved": False, "model_analytic_cancellation_proved": False,
            "reflected_core_budget_proved": False, "complete_goldbach_proof": False,
            "supplement_source_recompiled": False, "dependency_source_recompiled": False,
            "base_source_recompiled": False,
            "native_base_freshness_verified": False, "allowed_axioms": sorted(ALLOWED)}

    def label(self, value):
        path = Path(value).resolve()
        for actual, label in sorted(self.replacements, key=lambda p: len(str(p[0])), reverse=True):
            if beneath(path, actual):
                tail = path.relative_to(actual).as_posix()
                return label + ("/"+tail if tail != "." else "")
        return "external/"+path.name

    def portable(self, text):
        for actual, label in sorted(self.replacements, key=lambda p: len(str(p[0])), reverse=True):
            s = str(actual)
            text = text.replace(s, label).replace(s.replace("\\", "/"), label)
        text = re.sub(r"[A-Za-z]:[\\/][^\r\n\"']*", "external-path", text)
        return re.sub(r"/(?:home|Users|tmp|usr|opt|var|mnt)/[^\s\"']*", "external-path", text)

    def write_json(self, path, value):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(value, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")

    def run(self, command, cwd, env, log, failure):
        started = time.monotonic()
        proc = subprocess.run([str(x) for x in command], cwd=cwd, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace")
        path = self.logs / log
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.portable(proc.stdout), encoding="utf-8")
        self.commands.append({
            "command": [self.label(x) if isinstance(x, Path) else self.portable(str(x)) for x in command],
            "cwd": self.label(cwd), "returncode": proc.returncode,
            "elapsed_seconds": time.monotonic()-started,
            "log": path.relative_to(self.supplement).as_posix(), "log_sha256": sha(path)})
        if proc.returncode:
            raise VerificationError(failure+" See "+self.commands[-1]["log"]+".")
        return proc.stdout

    def object(self, module):
        rel = Path(*module.split(".")).with_suffix(".olean")
        for lib in self.libs:
            if (lib / rel).is_file():
                return lib / rel
        raise VerificationError("Missing external object: "+module)

    def dependencies(self, suffix):
        git = shutil.which("git")
        if not git:
            raise VerificationError("Git is required for locked dependency checks.")
        records = []
        for package in self.manifest["packages"]:
            name, rev = package.get("name", ""), package.get("rev", "")
            if (package.get("type") != "git" or not re.fullmatch(r"[A-Za-z0-9_.-]+", name)
                    or not re.fullmatch(r"[0-9a-f]{40}", rev)):
                raise VerificationError("Every dependency must have a fully pinned Git revision.")
            path = self.base / ".lake/packages" / name
            head = self.run([git, "-C", path, "rev-parse", "HEAD"], self.base, self.native_env,
                            "dependencies/"+name+"-head-"+suffix+".log", "Dependency revision query failed.")
            status = self.run([git, "-C", path, "status", "--porcelain", "--untracked-files=no"],
                              self.base, self.native_env, "dependencies/"+name+"-status-"+suffix+".log",
                              "Dependency status query failed.")
            if head.strip() != rev or status.strip():
                raise VerificationError("Dependency differs from its clean locked source: "+name)
            records.append({"name": name, "revision": rev, "actual_revision": head.strip(),
                            "tracked_source_clean": True, "passed": True})
        return records

    def verify(self):
        self.public = discover_public_base(self.root)
        self.base = Path(self.args.base).expanduser().resolve() if self.args.base else self.public
        if not looks_like_base(self.base):
            raise VerificationError("--base must name an already-built pinned base lean/ project.")
        self.lean = executable(self.args.lean_bin, "lean", "Lean")
        self.lake = executable(self.args.lake_bin,
                               self.lean.parent / ("lake.exe" if os.name == "nt" else "lake"), "Lake")
        self.dependency_root = (self.root.parent.parent / "fractional-marking-20261204" / "lean").resolve()
        if not (self.dependency_root/DEPENDENCY_OWNER).is_dir():
            raise VerificationError("Checked-in Fractional source dependency directory is missing.")
        build_parent = Path(self.args.build_dir).expanduser().resolve() if self.args.build_dir else self.root/"build"
        bad = [self.base/".lake", self.base/"GoldbachChowla", self.base/"ErdosStraus",
               self.public/"GoldbachChowla", self.public/"ErdosStraus", self.root/OWNER,
               self.dependency_root/DEPENDENCY_OWNER]
        if build_parent in [self.root, self.base, self.public, self.dependency_root] or any(beneath(build_parent, p) for p in bad):
            raise VerificationError("--build-dir must not overlap source or base library directories.")
        self.build = build_parent / ("verify-"+self.run_id)
        self.build.mkdir(parents=True, exist_ok=False)
        self.replacements += [(self.public, "public-base"), (self.base, "base"),
                              (self.dependency_root, "fractional-dependency/lean"),
                              (self.build, "supplement-build"), (self.lean.parent, "toolchain/bin"),
                              (self.lake.parent, "lake-bin")]
        for project in [self.root, self.public, self.base, self.dependency_root]:
            if (project/"lean-toolchain").read_text(encoding="utf-8-sig").strip() != TOOLCHAIN:
                raise VerificationError("A lean-toolchain file differs from "+TOOLCHAIN+".")
        compared_sources = compare_base_sources(self.public, self.base)
        parsed_hashes = {}
        sources, source_roots, code, imports = fresh_source_closure(
            self.root, self.dependency_root, parsed_hashes)
        self.sources, self.source_roots = sources, source_roots
        self.guards = {"public_base": base_snapshot(self.public), "built_base": base_snapshot(self.base),
                       "supplement": own_snapshot(self.root),
                       "fractional_dependency": selected_dependency_snapshot(self.dependency_root, sources)}
        check_parsed_source_snapshot(sources, source_roots, parsed_hashes, self.guards)
        self.result["source_sha256_before"] = self.guards
        self.result["source_snapshot_sha256_before"] = digest(self.guards)
        self.result["base_source_comparison"] = {"checked_count": compared_sources,
            "byte_for_byte_equal": True, "same_directory": self.base == self.public}
        self.manifest = json.loads((self.base/"lake-manifest.json").read_text(encoding="utf-8-sig"))
        public_lock = json.loads((self.public/"lake-manifest.json").read_text(encoding="utf-8-sig"))
        for lock in [self.manifest, public_lock]:
            if next((p.get("rev") for p in lock.get("packages", []) if p.get("name") == "mathlib"), None) != MATHLIB:
                raise VerificationError("Both manifests must lock Mathlib "+MATHLIB+".")
        pins = lambda lock: {p["name"]: (p.get("type"), p.get("rev")) for p in lock["packages"]}
        if pins(self.manifest) != pins(public_lock):
            raise VerificationError("Public and built dependency pins differ.")
        self.result["mathlib_revision"] = MATHLIB
        self.native_env = dict(os.environ)
        self.native_env.pop("LEAN_PATH", None); self.native_env.pop("LEAN_SRC_PATH", None)
        self.native_env["PATH"] = str(self.lean.parent)+os.pathsep+self.native_env.get("PATH", "")
        version = self.run([self.lean, "--version"], self.root, self.native_env,
                           "lean-version.log", "Lean version query failed.").strip()
        if not re.search(r"\(version 4\.35\.0(?:,|\))", version):
            raise VerificationError("Exactly release Lean 4.35.0 is required.")
        self.result["lean_version"] = version
        self.result["tool_sha256_before"] = {"lean": sha(self.lean), "lake": sha(self.lake)}
        prefix = Path(self.run([self.lean, "--print-prefix"], self.root, self.native_env,
                               "lean-prefix.log", "Lean prefix query failed.").strip()).resolve()
        builtin = prefix/"lib/lean"
        if not builtin.is_dir():
            raise VerificationError("Selected Lean builtin object directory is missing.")
        self.replacements.append((prefix, "toolchain"))
        (self.logs/"lean-prefix.log").write_text("toolchain\n", encoding="utf-8")
        self.commands[-1]["log_sha256"] = sha(self.logs/"lean-prefix.log")
        self.result["dependency_checks_before"] = self.dependencies("before")
        self.run([self.lake, "--no-ansi", "--no-build", "--rehash", "--no-cache", "build", "GoldbachChowla"],
                 self.base, self.native_env, "native-base-freshness.log",
                 "Native Lake found missing/stale artifacts; rebuild the pinned base first.")
        self.result["native_base_freshness_verified"] = True
        base_lib = self.base/".lake/build/lib/lean"
        if not base_lib.is_dir():
            raise VerificationError("Built base object directory is missing.")
        package_libs = [p/".lake/build/lib/lean" for p in sorted((self.base/".lake/packages").iterdir())
                        if (p/".lake/build/lib/lean").is_dir()]
        self.libs = [base_lib, *package_libs, builtin]
        self.env = dict(self.native_env)
        self.env["LEAN_PATH"] = os.pathsep.join(map(str, [self.build, *self.libs]))
        static = [{"module": m, "file": sources[m].relative_to(self.public.parent).as_posix(),
                   "owner": OWNER if in_namespace(m, OWNER) else DEPENDENCY_OWNER,
                   "passed": not forbidden_tokens(code[m]), "forbidden_tokens": forbidden_tokens(code[m])}
                  for m in sorted(sources)]
        self.result["source_static_checks"] = static
        if any(not row["passed"] for row in static):
            raise VerificationError("A supplementary source contains a prohibited proof/execution token.")
        order = compile_order(sources, imports)
        owned_order = [m for m in order if in_namespace(m, OWNER)]
        dependency_order = [m for m in order if in_namespace(m, DEPENDENCY_OWNER)]
        self.result["module_count"] = len(owned_order)
        self.result["dependency_module_count"] = len(dependency_order)
        self.result["module_compile_order"] = owned_order
        self.result["dependency_module_compile_order"] = dependency_order
        self.result["fresh_module_compile_order"] = order
        external_direct = sorted(set(AUDIT_IMPORTS + [m for values in imports.values() for m in values
                                  if not fresh_namespace(m)]))
        probe = self.logs/"external-imports.lean"
        probe.write_text("\n".join(["import "+m for m in external_direct] +
            ["open Lean Elab Command", "run_cmd do", "  let env := ← getEnv",
             "  for m in env.header.moduleNames do", '    logInfo m!"TYPEII_EXTERNAL_MODULE {m}"'])+"\n",
            encoding="utf-8")
        output = self.run([self.lean, "-j1", "--root="+str(self.supplement), probe], self.root, self.env,
                          "external-imports.log", "External import probe failed.")
        ext_modules = sorted(set(re.findall(r"TYPEII_EXTERNAL_MODULE (\S+)", output)))
        if (not ext_modules or not set(external_direct) <= set(ext_modules)
                or any(fresh_namespace(m) for m in ext_modules)):
            raise VerificationError("External import inventory is incomplete.")
        self.external = {m: self.object(m) for m in ext_modules}
        self.external_before = {m: artifact_hashes(p) for m, p in self.external.items()}
        if any("olean" not in x for x in self.external_before.values()):
            raise VerificationError("An imported object disappeared before hashing.")
        self.result["external_import_artifacts_sha256_before"] = self.external_before
        self.result["external_import_artifact_locations"] = {m: self.label(p) for m, p in self.external.items()}
        self.result["external_import_count"] = len(ext_modules)
        self.result["external_probe_sha256"] = sha(probe)
        records, dependency_records = [], []
        for module in order:
            src = sources[module]
            source_root = source_roots[module]
            owner = OWNER if in_namespace(module, OWNER) else DEPENDENCY_OWNER
            guard = "supplement" if owner == OWNER else "fractional_dependency"
            if sha(src) != self.guards[guard][src.relative_to(source_root).as_posix()]:
                raise VerificationError("Supplementary source changed before compilation: "+module)
            fingerprints = {}
            for imported in imports[module]:
                obj = self.compiled.get(imported) if fresh_namespace(imported) else self.external.get(imported)
                if obj is None:
                    raise VerificationError("Direct import was not guarded: "+imported)
                fingerprints[imported] = artifact_hashes(obj)
                if fingerprints[imported] != self.compiled_before.get(imported, self.external_before.get(imported)):
                    raise VerificationError("A direct-import artifact changed before "+module)
            obj = self.build / Path(*module.split(".")).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            self.run([self.lean, "-j1", "-o", obj, src.relative_to(source_root).as_posix()],
                     source_root, self.env, "modules/"+module+".log", "Source compilation failed: "+module)
            generated = artifact_hashes(obj)
            required = {"olean"}
            if re.search(r"^\s*module\s*$", code[module], re.M):
                required |= {"olean.server", "olean.private"}
            if not required <= set(generated):
                raise VerificationError("Incomplete fresh artifacts: "+module)
            self.compiled[module], self.compiled_before[module] = obj, generated
            record = {"module": module, "owner": owner,
                      "file": src.relative_to(source_root).as_posix(),
                      "repository_file": src.relative_to(self.public.parent).as_posix(),
                      "source_root": self.label(source_root),
                      "recompiled": True, "reused": False, "source_sha256": sha(src),
                      "artifacts_sha256": generated, "direct_import_artifacts_sha256": fingerprints}
            (records if owner == OWNER else dependency_records).append(record)
            print(json.dumps({"module": module, "status": "recompiled"}), flush=True)
        self.result["compiled_modules"] = records
        self.result["compiled_dependency_modules"] = dependency_records
        self.result["supplement_source_recompiled"] = len(records) == len(owned_order)
        self.result["dependency_source_recompiled"] = len(dependency_records) == len(dependency_order)
        audit_file = self.logs/"declaration-audit.lean"
        audit_file.write_text(audit_probe(order, code), encoding="utf-8")
        output = self.run([self.lean, "-j1", "--root="+str(self.supplement), audit_file], self.root, self.env,
                          "declaration-types-and-axioms.log", "Lean declaration audit failed.")
        if "sorryAx" in output or "⋯" in output or "…" in output:
            raise VerificationError("A forbidden axiom or pretty-printer omission appears in the audit.")
        decls = re.findall(r"TYPEII_ENV_DECL (\S+) (\S+) private=(true|false)", output)
        safety = {n: {"unsafe": u == "true", "partial": p == "true"} for n, u, p in re.findall(
            r"TYPEII_ENV_SAFETY (\S+) unsafe=(true|false) partial=(true|false)", output)}
        axs = {n: sorted(x.strip() for x in a.split(",") if x.strip())
               for n, a in re.findall(r"TYPEII_ENV_AXIOMS (\S+) \[([^\]]*)\]", output)}
        types = parse_types(self.portable(output))
        count = re.search(r"TYPEII_ENV_COUNT (\d+)", output)
        edges = re.search(r"TYPEII_ENV_LOGICAL_EDGE_COUNT (\d+)", output)
        union = re.search(r"TYPEII_ENV_AXIOM_UNION \[([^\]]*)\]", output)
        names = {n for _, n, _ in decls}
        modules_seen = set(re.findall(r"TYPEII_ENV_MODULE (\S+)", output))
        closure = set(re.findall(r"TYPEII_ENV_IMPORT (\S+)", output))
        if (not count or not edges or union is None or int(count[1]) == 0
                or int(count[1]) != len(decls) or len(names) != len(decls)
                or names != set(types) or names != set(axs) or names != set(safety)
                or modules_seen != set(order) or closure != set(ext_modules) | set(order)):
            raise VerificationError("Declaration/type/import inventory is inconsistent.")
        union_names = sorted(x.strip() for x in union[1].split(",") if x.strip())
        if not set(union_names) <= ALLOWED:
            raise VerificationError("Forbidden axiom in the union.")
        inventory = []
        for module, name, private in decls:
            if safety[name]["unsafe"] or safety[name]["partial"] or not set(axs[name]) <= ALLOWED:
                raise VerificationError("Unsafe/partial or forbidden-axiom declaration: "+name)
            inventory.append({"name": name, "module": module, "file": module.replace(".", "/")+".lean",
                              "private": private == "true", "type": types[name],
                              "axioms": axs[name], "safety": safety[name], "passed": True})
        self.result["declarations"] = inventory
        if not set(REQUIRED_TERMINALS.values()) <= names:
            raise VerificationError("A required source/analytic bridge terminal is missing from the audited inventory.")
        self.result["required_terminal_names"] = REQUIRED_TERMINALS
        self.result["unconditional_support_cardinality_proved"] = True
        self.result["signed_single_box_main_scale_proved"] = True
        self.result["low_product_bv_error_bridge_proved"] = True
        self.result["complete_low_product_payout_proved"] = True
        self.result["low_product_payout_scope"] = (
            "Complete canonical quotient/original rectangles; fixed delta,eta>0, "
            "N^delta<=U, V>=1, 1<=R<=N, prime p>=N^eta, p*R<=Q within "
            "the old sqrt(N)/log^b(N) BV range and 2*p<N. Precision fixes b "
            "before N and cutoffs. Includes selected logarithmically many dyadic indices.")
        self.result["support_count_scope"] = (
            "Original actualSource only; fixed epsilon>0, prime p, M>=1, "
            "epsilon*log N<=log H in actual dyadic integer rectangles. "
            "Threshold uniform in p,V,M,H; no residual sparsity assertion.")
        self.result["audited_declaration_count"] = len(inventory)
        self.result["private_declaration_count"] = sum(row["private"] for row in inventory)
        self.result["theorem_count"] = len(re.findall(r"TYPEII_ENV_THEOREM (\S+) (\S+)", output))
        self.result["logical_kernel_dependency_edges_checked"] = int(edges[1])
        self.result["dependency_axiom_union"] = union_names
        self.result["axiom_check_method"] = "Lean.collectAxioms for every TypeIIDefects-owned checked declaration, including private/generated declarations."
        self.result["safety_check_method"] = "Reject all owned unsafe/partial declarations and unsafe/partial direct kernel type/value dependencies; no runtime-companion exception."
        self.result["audit_probe_sha256"] = sha(audit_file)
        self.result["dependency_checks_after"] = self.dependencies("after")
        if self.result["dependency_checks_after"] != self.result["dependency_checks_before"]:
            raise VerificationError("Dependency revision or cleanliness changed.")

    def finish(self):
        if self.guards:
            parsed_hashes = {}
            current_sources, current_roots, _, _ = fresh_source_closure(
                self.root, self.dependency_root, parsed_hashes)
            after = {"public_base": base_snapshot(self.public), "built_base": base_snapshot(self.base),
                     "supplement": own_snapshot(self.root),
                     "fractional_dependency": selected_dependency_snapshot(self.dependency_root, current_sources)}
            check_parsed_source_snapshot(current_sources, current_roots, parsed_hashes, after)
            self.result["source_sha256_after"], self.result["source_unchanged"] = after, after == self.guards
            if after != self.guards:
                raise VerificationError("A guarded source/configuration changed during verification.")
        if self.external_before:
            after = {m: artifact_hashes(p) for m, p in self.external.items()}
            self.result["external_import_artifacts_sha256_after"] = after
            self.result["external_import_artifacts_unchanged"] = after == self.external_before
            if after != self.external_before:
                raise VerificationError("An external import artifact changed.")
        if self.compiled_before:
            after = {m: artifact_hashes(p) for m, p in self.compiled.items()}
            self.result["fresh_supplement_artifacts_sha256_after"] = after
            self.result["fresh_supplement_artifacts_unchanged"] = after == self.compiled_before
            dependency_after = {m: value for m, value in after.items()
                                if in_namespace(m, DEPENDENCY_OWNER)}
            self.result["fresh_dependency_artifacts_sha256_after"] = dependency_after
            self.result["fresh_dependency_artifacts_unchanged"] = dependency_after == {
                m: value for m, value in self.compiled_before.items() if in_namespace(m, DEPENDENCY_OWNER)}
            if after != self.compiled_before:
                raise VerificationError("Fresh supplementary artifacts changed during audit.")
        if hasattr(self, "lean") and hasattr(self, "lake"):
            after = {"lean": sha(self.lean), "lake": sha(self.lake)}
            self.result["tool_sha256_after"] = after
            if after != self.result.get("tool_sha256_before", after):
                raise VerificationError("Selected tool executable changed during verification.")

    def save(self):
        self.result["finished_utc"], self.result["commands"] = now(), self.commands
        self.result["verification_log_directory"] = self.logs.relative_to(self.supplement).as_posix()
        self.write_json(self.logs/"result.json", self.result)
        self.write_json(self.verification/"verification.json", self.result)
        current = own_snapshot(self.root)
        public = getattr(self, "public", None)
        repo = public.parent if public is not None else self.root.parents[2]
        prefix = self.root.relative_to(repo).as_posix()
        source_hashes = {prefix+"/"+name: value for name, value in current.items()}
        dependency_hashes = {}
        if hasattr(self, "sources"):
            dependency_prefix = self.dependency_root.relative_to(repo).as_posix()
            dependency_hashes = {dependency_prefix+"/"+name: value for name, value in
                                 selected_dependency_snapshot(self.dependency_root, self.sources).items()}
            source_hashes.update(dependency_hashes)
        manifest = {
            "date": "2026-12-05", "module_count": self.result.get("module_count", len(own_sources(self.root))),
            "dependency_module_count": self.result.get("dependency_module_count", len([
                m for m in getattr(self, "sources", {}) if in_namespace(m, DEPENDENCY_OWNER)])),
            "scope": self.result["scope"],
            "source_bytes_preserved_from_verified_snapshot":
                self.result["status"] == "passed" and self.result.get("source_unchanged") is True,
            "source_sha256": source_hashes,
            "dependency_source_sha256": dependency_hashes,
            "verifier_sha256": sha(self.root/"verify_typeii.py"),
            "lean_version": self.result.get("lean_version"),
            "mathlib_revision": self.result.get("mathlib_revision", MATHLIB),
            "compiled_base_source_bytes_match_this_repository":
                self.result.get("base_source_comparison", {}).get("byte_for_byte_equal", False),
            "verification_report": "supplements/typeii-defects-20261205/verification/verification.json",
            "unconditional_support_cardinality_proved": self.result.get("unconditional_support_cardinality_proved", False),
            "signed_single_box_main_scale_proved": self.result.get("signed_single_box_main_scale_proved", False),
            "support_count_scope": self.result.get("support_count_scope"),
            "complete_low_product_payout_proved": self.result.get("complete_low_product_payout_proved", False),
            "low_product_payout_scope": self.result.get("low_product_payout_scope"),
            "reflected_core_budget_proved": False,
        }
        self.write_json(self.verification/"source_manifest.json", manifest)


def main(argv=None):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(prog="verify_typeii.py", description=__doc__)
    parser.add_argument("--base", help="Already-built pinned base lean/; default: public repository lean/.")
    parser.add_argument("--lean-bin", help="Lean 4.35.0 executable; default: lean on PATH.")
    parser.add_argument("--lake-bin", help="Lake executable; default: sibling of selected Lean.")
    parser.add_argument("--build-dir", help="Parent for isolated fresh build; default: supplement lean/build.")
    args = parser.parse_args(argv)
    verifier = Verifier(Path(__file__).resolve().parent, args)
    code = 0
    try:
        verifier.verify(); verifier.finish(); verifier.result["status"] = "passed"
    except (VerificationError, OSError, subprocess.SubprocessError, ValueError, KeyError) as exc:
        code = 1
        verifier.result["status"], verifier.result["failure_reason"] = "failed", verifier.portable(str(exc))
        try:
            verifier.finish()
        except (VerificationError, OSError, ValueError) as guard:
            verifier.result["guard_failure"] = verifier.portable(str(guard))
    finally:
        verifier.save()
    keys = ["status", "scope", "module_count", "dependency_module_count",
            "supplement_source_recompiled", "dependency_source_recompiled", "native_base_freshness_verified",
            "audited_declaration_count", "private_declaration_count", "dependency_axiom_union",
            "failure_reason", "guard_failure", "verification_log_directory"]
    print(json.dumps({k: verifier.result[k] for k in keys if k in verifier.result},
                     ensure_ascii=False, indent=2), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
