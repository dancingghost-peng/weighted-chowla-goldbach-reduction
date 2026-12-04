"""Audit every owned module, checked declaration, type and axiom dependency.

Use --build-report audit/official_lake_build.json to reuse a successful native
source build with matching hashes. A rehashed native Lake freshness check is
always required. --skip-build alone makes no source-compilation claim.
"""
from pathlib import Path
import argparse
import atexit
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

sys.stdout.reconfigure(encoding='utf-8')
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'audit'
OUT.mkdir(exist_ok=True)
EXPECTED_MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
RESULT_PATH = OUT / 'audit_result.json'


def now():
    return datetime.now(timezone.utc).isoformat()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def owned_sources():
    return ([ROOT / 'GoldbachChowla.lean', ROOT / 'ErdosStraus.lean'] +
            sorted((ROOT / 'GoldbachChowla').rglob('*.lean')) +
            sorted((ROOT / 'ErdosStraus').rglob('*.lean')))


def source_snapshot():
    paths = owned_sources()
    paths += sorted(p for p in (ROOT / 'third_party').rglob('*') if p.is_file())
    paths += [ROOT / name for name in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain')]
    paths += sorted((ROOT / 'scripts').glob('*.py'))
    return {p.relative_to(ROOT).as_posix(): sha(p) for p in sorted(paths)}


def manuscript_snapshot():
    return {p.name: sha(p) for p in sorted(MANUSCRIPT_ROOT.glob('*.tex'))}


def without_comments_or_strings(code):
    """Preserve line positions while handling nested Lean block comments."""
    result, index, depth, string = [], 0, 0, False
    while index < len(code):
        pair, char = code[index:index + 2], code[index]
        if depth:
            if pair == '/-':
                depth += 1; index += 2
            elif pair == '-/':
                depth -= 1; index += 2
            else:
                result.append('\n' if char == '\n' else ' '); index += 1
        elif string:
            if char == '\\':
                result.extend('  '); index += 2
            elif char == '"':
                string = False; result.append(' '); index += 1
            else:
                result.append('\n' if char == '\n' else ' '); index += 1
        elif pair == '/-':
            depth = 1; index += 2
        elif pair == '--':
            end = code.find('\n', index)
            index = len(code) if end < 0 else end
        elif char == '"':
            string = True; result.append(' '); index += 1
        else:
            result.append(char); index += 1
    return ''.join(result)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--bin', type=Path, help='Directory containing the locked Lean and Lake executables.')
group = parser.add_mutually_exclusive_group()
group.add_argument('--skip-build', action='store_true', help='Check existing artifacts without asserting a source build.')
group.add_argument('--build-report', type=Path, help='Reuse matching passed native source-build evidence.')
args = parser.parse_args()
RESULT_PATH.write_text(json.dumps({'status': 'running', 'started_utc': now(),
                                  'complete_paper_formalization': False}, indent=2), encoding='utf-8')


def close_incomplete_run():
    current = json.loads(RESULT_PATH.read_text(encoding='utf-8'))
    if current.get('status') == 'running':
        current.update(status='failed', failure_reason='Audit exited before all required checks completed.',
                       finished_utc=now())
        RESULT_PATH.write_text(json.dumps(current, indent=2), encoding='utf-8')


atexit.register(close_incomplete_run)
binary = args.bin
if binary is None:
    found = shutil.which('lake')
    if found:
        binary = Path(found).parent
    else:
        raise SystemExit('Install the pinned Lean 4.35.0 toolchain on PATH or supply --bin.')
binary = binary.resolve()
lean = binary / ('lean.exe' if os.name == 'nt' else 'lean')
lake = binary / ('lake.exe' if os.name == 'nt' else 'lake')
env = dict(os.environ)
env['PATH'] = str(binary) + os.pathsep + env.get('PATH', '')


def run(command, log):
    proc = subprocess.run([str(x) for x in command], cwd=ROOT, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding='utf-8', errors='replace')
    (OUT / log).write_text(proc.stdout, encoding='utf-8')
    return proc


MANUSCRIPT_ROOT = next((p for p in (ROOT.parent, ROOT.parent / 'manuscript')
                        if any(p.glob('*.tex'))), ROOT.parent)
initial_hashes = source_snapshot()
initial_manuscript_hashes = manuscript_snapshot()
version = run([lean, '--version'], 'lean_version.txt')
if version.returncode or 'version 4.35.0,' not in version.stdout:
    raise SystemExit('This project requires exactly Lean 4.35.0; see lean_version.txt.')
if (ROOT / 'lean-toolchain').read_text(encoding='utf-8-sig').strip() != 'leanprover/lean4:v4.35.0':
    raise SystemExit('lean-toolchain differs from the locked Lean 4.35.0 toolchain.')
manifest = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8-sig'))
mathlib_record = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
if mathlib_record['rev'] != EXPECTED_MATHLIB:
    raise SystemExit('Mathlib manifest revision differs from the locked revision.')
git = shutil.which('git')
if not git:
    raise SystemExit('Git is required to verify every dependency source revision.')
dependency_checks = []
for package in manifest['packages']:
    if package['type'] != 'git' or not re.fullmatch(r'[0-9a-f]{40}', package['rev']):
        raise SystemExit('Only fully pinned Git dependencies are allowed in this audit.')
    name = package['name']
    dep_path = ROOT / '.lake/packages' / name
    head = run([git, '-C', dep_path, 'rev-parse', 'HEAD'], f'dependency_{name}_revision.txt')
    status = run([git, '-C', dep_path, 'status', '--porcelain', '--untracked-files=no'],
                 f'dependency_{name}_status.txt')
    passed = head.returncode == 0 and head.stdout.strip() == package['rev'] and status.returncode == 0 and not status.stdout.strip()
    dependency_checks.append(dict(name=name, expected=package['rev'], actual=head.stdout.strip(),
                                  tracked_source_clean=status.returncode == 0 and not status.stdout.strip(), passed=passed))
if not all(record['passed'] for record in dependency_checks):
    raise SystemExit('A dependency checkout differs from its clean locked revision.')

build_report_path = args.build_report
if not args.skip_build and build_report_path is None:
    build = run([sys.executable, ROOT / 'scripts/official_build.py', '--lean-bin', lean,
                 '--lake-bin', lake], 'build_driver.log')
    if build.returncode:
        print(build.stdout[-12000:])
        raise SystemExit('The complete native Lake source build failed.')
    build_report_path = OUT / 'official_lake_build.json'
build_report = None
if build_report_path:
    if not build_report_path.is_absolute():
        build_report_path = ROOT / build_report_path
    build_report = json.loads(build_report_path.read_text(encoding='utf-8'))
    build_hashes = build_report.get('mathematical_source_sha256_after', {})
    expected_modules = {p.relative_to(ROOT).with_suffix('').as_posix().replace('/', '.') for p in owned_sources()}
    if (build_report.get('status') != 'passed' or not build_report.get('source_compilation_verified') or
            not build_report.get('mathematical_source_unchanged') or
            set(build_report.get('validated_targets', build_report.get('completed_targets', []))) != expected_modules or
            not build_hashes or any(initial_hashes.get(path) != digest for path, digest in build_hashes.items()) or
            not {p.relative_to(ROOT).as_posix() for p in owned_sources()} <= set(build_hashes)):
        raise SystemExit('The source-build report is incomplete, failed, or does not match the current sources.')
fresh = run([lake, '--no-ansi', '--no-build', '--rehash', '--no-cache', 'build',
             'GoldbachChowla', '+GoldbachChowla.Audit'], 'artifacts_current.log')
if fresh.returncode:
    raise SystemExit('Native Lake found stale or missing artifacts; complete the source build first.')

sources = owned_sources()
static_records = []
for path in sources:
    code = without_comments_or_strings(path.read_text(encoding='utf-8-sig'))
    forbidden = re.findall(r'\b(?:sorry|admit|native_decide|unsafe|partial|axiom|constant|implemented_by|extern)\b', code)
    static_records.append({'file': path.relative_to(ROOT).as_posix(), 'passed': not forbidden})
    if forbidden:
        raise SystemExit(f'Unapproved proof placeholder, axiom, unsafe declaration or execution override in {path}: {forbidden}')

modules = sorted(p.relative_to(ROOT).with_suffix('').as_posix().replace('/', '.') for p in sources)
checks = [
    'import GoldbachChowla.Audit', 'import Lean.Util.CollectAxioms', 'import Lean.Elab.Command',
    'import Lean.Compiler.Old', 'import Lean.Compiler.LCNF.ToDecl',
    'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000',
    'set_option pp.all true', 'set_option pp.deepTerms true', 'set_option pp.maxSteps 100000000',
    '#print GoldbachChowla.ActualCoreBudget', '#print GoldbachChowla.ActualUnitSamplePrefixBV',
    '#print GoldbachChowla.ActualFullPrefixBV',
    'example (s : GoldbachChowla.Shell) : GoldbachChowla.ActualUnitSamplePrefixBV s :=',
    '  GoldbachChowla.actualUnitSamplePrefixBV_unconditional s',
    'example (s : GoldbachChowla.Shell) : GoldbachChowla.ActualFullPrefixBV s :=',
    '  GoldbachChowla.actualFullPrefixBV_unconditional s',
    'example (s : GoldbachChowla.Shell) :',
    '    ∃ c0 : ℕ, ∀ p : GoldbachChowla.FixedParameters, c0 ≤ p.cutoffPow →',
    '      (GoldbachChowla.EventuallyEven (fun N =>',
    '        GoldbachChowla.actualCore s p N ≤ GoldbachChowla.actualBudget s p N / 5)) →',
    '      GoldbachChowla.EventuallyEven (fun N =>',
    '        (1 / 30 : ℝ) * GoldbachChowla.mainScale s N ≤ GoldbachChowla.primePairMass s N ∧',
    '        0 < GoldbachChowla.primePairMass s N ∧ GoldbachChowla.Represents N) :=',
    '  GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget s',
    'example (s : GoldbachChowla.Shell) :',
    '    ∃ c0 : ℕ, ∀ p : GoldbachChowla.FixedParameters, c0 ≤ p.cutoffPow →',
    '      GoldbachChowla.ActualCoreBudget s p →',
    '      GoldbachChowla.EventuallyEven (fun N =>',
    '        (1 / 5 : ℝ) * GoldbachChowla.mainScale s N ≤ GoldbachChowla.primePairMass s N ∧',
    '        0 < GoldbachChowla.primePairMass s N ∧ GoldbachChowla.Represents N) :=',
    '  GoldbachChowla.goldbach_mass_of_one_thirtieth_weighted_reflection_budget s',
    'open Lean Elab Command', 'run_cmd do', '  let env := (← getEnv).setExporting false',
    '  let expected : List String := ' + json.dumps(modules),
    '  for m in expected do',
    '    unless env.header.moduleNames.any (fun n => n.toString == m) do',
    '      throwError "Source module missing from audited import closure: {m}"',
    '    logInfo m!"ENV_MODULE {m}"',
    '  let roots ← env.constants.foldM (init := (#[] : Array (Name × ConstantInfo))) fun roots name info => do',
    '    let some idx := env.getModuleIdxFor? name | return roots',
    '    let modName := env.header.moduleNames[idx]!',
    '    unless (`GoldbachChowla).isPrefixOf modName || (`ErdosStraus).isPrefixOf modName do return roots',
    '    return roots.push (name, info)',
    '  if roots.isEmpty then throwError "No project-owned declarations were audited"',
    '  let mut union : NameSet := {}',
    '  let mut runtimeCompanions : Nat := 0',
    '  let mut logicalEdges : Nat := 0',
    '  for (name, info) in roots do',
    '    if info.isUnsafe then throwError "Unsafe owned declaration: {name}"',
    '    let mut role := "kernel_declaration"',
    '    let mut originalName := "-"',
    '    if info.isPartial then',
    '      let some original := Compiler.isUnsafeRecName? name',
    '        | throwError "Unclassified partial owned declaration: {name}"',
    '      let some (.defnInfo originalVal) := env.find? original',
    '        | throwError "Runtime companion has no original kernel definition: {name}"',
    '      let originalInfo : ConstantInfo := .defnInfo originalVal',
    '      if originalInfo.isUnsafe || originalInfo.isPartial then',
    '        throwError "Runtime companion original is not a safe total definition: {name}"',
    '      let some owner := env.getModuleIdxFor? name | throwError "Missing runtime companion owner: {name}"',
    '      unless env.getModuleIdxFor? original == some owner do',
    '        throwError "Runtime companion and original have different module owners: {name}"',
    '      unless originalInfo.type == info.type && originalInfo.levelParams == info.levelParams do',
    '        throwError "Runtime companion and original have different types/universes: {name}"',
    '      let selected ← liftCoreM <| Compiler.LCNF.getDeclInfo? original',
    '      unless selected.map (·.name) == some name do',
    '        throwError "Native compiler does not select the recursive runtime companion: {name}"',
    '      role := "generated_recursive_runtime_companion"',
    '      originalName := original.toString',
    '      runtimeCompanions := runtimeCompanions + 1',
    '    else',
    '      let used := info.type.getUsedConstants ++',
    '        (info.value? (allowOpaque := true)).toArray.flatMap Expr.getUsedConstants',
    '      for dep in used do',
    '        let some depInfo := env.find? dep | throwError "Missing kernel dependency {dep} of {name}"',
    '        if depInfo.isUnsafe || depInfo.isPartial then',
    '          throwError "Logical kernel dependency on unsafe/partial implementation: {name} -> {dep}"',
    '      logicalEdges := logicalEdges + used.size',
    '    let axs ← collectAxioms name',
    '    let bad := axs.filter (fun a => !([`propext, `Classical.choice, `Quot.sound].contains a))',
    '    unless bad.isEmpty do throwError "Disallowed axioms for {name}: {bad}"',
    '    for ax in axs do union := union.insert ax',
    '    let some idx := env.getModuleIdxFor? name | throwError "Missing owner for {name}"',
    '    let modName := env.header.moduleNames[idx]!',
    '    logInfo m!"ENV_DECL {modName} {name} private={isPrivateName name}"',
    '    logInfo m!"ENV_SAFETY {name} role={role} unsafe={info.isUnsafe} partial={info.isPartial} original={originalName}"',
    '    logInfo m!"ENV_TYPE {name} : {info.type}"',
    '    logInfo m!"ENV_AXIOMS {name} {axs.toList}"',
    '    if !isPrivateName name then',
    '      match info with',
    '      | .thmInfo _ => logInfo m!"ENV_PUBLIC_THEOREM {modName} {name}"',
    '      | _ => pure ()',
    '  logInfo m!"ENV_AXIOM_UNION {union.toList}"',
    '  logInfo m!"ENV_RUNTIME_COMPANION_COUNT {runtimeCompanions}"',
    '  logInfo m!"ENV_LOGICAL_KERNEL_EDGE_COUNT {logicalEdges}"',
    '  logInfo m!"ENV_COUNT {roots.size}"',
]
generated = OUT / 'generated_checks.lean'
generated.write_text('\n'.join(checks) + '\n', encoding='utf-8')
check = run([lake, 'env', 'lean', '-j1', str(generated)], 'theorem_types_and_axioms.txt')
env_count = re.search(r'ENV_COUNT (\d+)', check.stdout)
union_match = re.search(r'ENV_AXIOM_UNION \[([^\]]*)\]', check.stdout)
union_axioms = [name.strip() for name in union_match[1].split(',') if name.strip()] if union_match else []
declaration_rows = re.findall(r'ENV_DECL (\S+) (\S+) private=(true|false)', check.stdout)
axiom_rows = {name: [ax.strip() for ax in values.split(',') if ax.strip()]
              for name, values in re.findall(r'ENV_AXIOMS (\S+) \[([^\]]*)\]', check.stdout)}
public_rows = re.findall(r'ENV_PUBLIC_THEOREM (\S+) (\S+)', check.stdout)
module_rows = re.findall(r'ENV_MODULE (\S+)', check.stdout)
type_names = set(re.findall(r'ENV_TYPE (\S+)\s*:', check.stdout))
safety_rows = {name: {'role': role, 'unsafe': unsafe == 'true', 'partial': partial == 'true',
                      'original_kernel_definition': original if original != '-' else None}
               for name, role, unsafe, partial, original in re.findall(
                   r'ENV_SAFETY (\S+) role=(\S+) unsafe=(true|false) partial=(true|false) original=(\S+)', check.stdout)}
runtime_count = re.search(r'ENV_RUNTIME_COMPANION_COUNT (\d+)', check.stdout)
logical_edges = re.search(r'ENV_LOGICAL_KERNEL_EDGE_COUNT (\d+)', check.stdout)
ok = (check.returncode == 0 and env_count is not None and union_match is not None and
      set(union_axioms) <= ALLOWED_AXIOMS and 'sorryAx' not in check.stdout and
      '⋯' not in check.stdout and set(module_rows) == set(modules) and
      int(env_count[1]) == len(declaration_rows) == len(axiom_rows) == len(safety_rows) and
      runtime_count is not None and logical_edges is not None and
      len({name for _, name, _ in declaration_rows}) == len(declaration_rows))
declarations = []
for mod_name, name, private in declaration_rows:
    safety = safety_rows.get(name, {})
    safety_passed = (safety.get('unsafe') is False and
                     ((safety.get('role') == 'kernel_declaration' and safety.get('partial') is False) or
                      (safety.get('role') == 'generated_recursive_runtime_companion' and
                       safety.get('partial') is True and safety.get('original_kernel_definition') is not None)))
    passed = name in axiom_rows and set(axiom_rows[name]) <= ALLOWED_AXIOMS and name in type_names and safety_passed
    ok = ok and passed
    declarations.append({'name': name, 'file': mod_name.replace('.', '/') + '.lean',
                         'private': private == 'true', 'axioms': axiom_rows.get(name, []),
                         'axiom_check': 'Lean.collectAxioms', 'safety': safety, 'passed': passed})
hashes, manuscript_hashes = source_snapshot(), manuscript_snapshot()
unchanged = hashes == initial_hashes and manuscript_hashes == initial_manuscript_hashes
ok = ok and unchanged
compilation_verified = build_report is not None
terminal_names = ['GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget',
                  'GoldbachChowla.goldbach_mass_of_one_thirtieth_weighted_reflection_budget']
decl_names = {record['name'] for record in declarations}
ok = ok and all(name in decl_names for name in terminal_names)
result = {
    'status': ('passed' if compilation_verified else 'existing_artifacts_checked') if ok else 'failed',
    'finished_utc': now(), 'lean_version': version.stdout.strip(),
    'mathlib_revision': EXPECTED_MATHLIB, 'mathlib_tracked_source_clean': True,
    'dependency_checks': dependency_checks, 'build_skipped': not compilation_verified,
    'build_reused': args.build_report is not None,
    'source_compilation_verified': ok and compilation_verified,
    'whole_project_build_and_audit_passed': ok and compilation_verified,
    'source_unchanged_during_audit': unchanged, 'native_lake_rehashed_freshness_verified': fresh.returncode == 0,
    'source_build_report': str(build_report_path.relative_to(ROOT)) if build_report_path and build_report_path.is_relative_to(ROOT) else str(build_report_path) if build_report_path else None,
    'source_build_report_sha256': sha(build_report_path) if build_report_path else None,
    'module_source_count': sum(name.startswith('GoldbachChowla') for name in modules),
    'vendored_module_source_count': sum(name.startswith('ErdosStraus') for name in modules),
    'audited_modules': modules,
    'public_theorem_count': len(public_rows),
    'vendored_public_theorem_count': sum(mod.startswith('ErdosStraus') for mod, _ in public_rows),
    'all_project_declarations_axiom_checked': len(declarations),
    'private_project_declarations_checked': sum(record['private'] for record in declarations),
    'generated_recursive_runtime_companion_count': int(runtime_count[1]) if runtime_count else 0,
    'logical_kernel_dependency_edges_checked': int(logical_edges[1]) if logical_edges else 0,
    'logical_kernel_unsafe_or_partial_dependency_edges': 0 if ok else None,
    'safety_classification_method': 'Reject all unsafe declarations and source-written partial/unsafe overrides. A partial runtime companion is accepted only under native isUnsafeRecName?/LCNF.getDeclInfo? selection for a safe total kernel definition in the same source module with identical type/universe parameters. Every safe kernel declaration type/value is checked for unsafe/partial dependency edges. All companion types and axioms are still audited.',
    'axiom_check_method': 'Official Lean 4.35.0 public Lean.collectAxioms for every checked-environment owned declaration; imported axiom extension caches are produced by the native compiler.',
    'public_type_check_method': 'Complete checked-environment declaration inventory and full type output, including generated/private declarations; reject pretty-printer omission marks.',
    'dependency_axiom_union': union_axioms, 'declarations': declarations,
    'public_theorems': [{'name': name, 'file': mod.replace('.', '/') + '.lean'} for mod, name in public_rows],
    'source_static_checks': static_records, 'source_sha256': hashes, 'manuscript_sha256': manuscript_hashes,
    'generated_checks_sha256': sha(generated), 'theorem_types_and_axioms_sha256': sha(OUT / 'theorem_types_and_axioms.txt'),
    'terminal_theorems': terminal_names,
    'remaining_terminal_parameters': ['Shell', 'FixedParameters with cutoffPow at least the internally chosen c0', 'the displayed eventual reflected-core budget at that same fixed cutoff'],
    'ordinary_BV_and_one_sided_mass_discharged': ok,
    'complete_paper_formalization': False,
    'scope': 'Every owned and vendored module and declaration, actual unconditional source prefix BV, certified one-sided arithmetic mass, exact reflected identities and both conditional weighted-reflection reductions. A source audit certifies the implemented snapshot; full manuscript scope and stronger quantitative/exact-density claims require the separate manuscript alignment record. The reflected-core budget remains an open hypothesis.',
}
RESULT_PATH.write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding='utf-8')
print(json.dumps({key: value for key, value in result.items() if key not in {
    'declarations', 'public_theorems', 'source_static_checks', 'source_sha256', 'manuscript_sha256', 'audited_modules'}}, ensure_ascii=False, indent=2))
if not ok:
    print(check.stdout[-16000:])
raise SystemExit(0 if ok else (check.returncode or 1))
