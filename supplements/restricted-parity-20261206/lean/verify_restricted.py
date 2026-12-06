"""Rebuild and audit every RestrictedParity declaration using the pinned base.

Python 3.9+, Lean 4.35.0 and an already-built baseline lean/ are required.
The checked-in Type II verifier supplies source parsing, subprocess logging,
artifact hashing and the complete declaration audit generator.
"""
from pathlib import Path
import argparse
import importlib.util
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SHARED = ROOT.parents[1] / 'typeii-defects-20261205/lean/verify_typeii.py'
spec = importlib.util.spec_from_file_location('_restricted_verifier', SHARED)
shared = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True
spec.loader.exec_module(shared)
MODULES = ['RestrictedParity.Incidence', 'RestrictedParity.SourceBridge',
           'RestrictedParity.SignedConstraints', 'RestrictedParity.DyadicEnergy']
TERMINALS = ['one_sided_error_lower', 'actual_source_error_lower',
             'actual_composite_two_short_primes', 'frozen_high_obstruction',
             'high_rank_residual_solution', 'rank_five_added_cost',
             'trial_lower_of_energy']
SCOPE = ('Finite incidence and restricted compensation bounds, the actual-source '
         'two-small-primes bridge under an explicit logarithmic cutoff, signed '
         'detector and rank constraints, and the conditional finite dyadic energy criterion.')


def sources():
    found = {p.relative_to(ROOT).with_suffix('').as_posix().replace('/', '.'): p
             for p in (ROOT / 'RestrictedParity').glob('*.lean')}
    if set(found) != set(MODULES):
        raise shared.VerificationError('Unexpected or missing owning module.')
    return found


class Verifier(shared.Verifier):
    def snapshot(self):
        files = [*sources().values(), ROOT / 'lean-toolchain', Path(__file__), SHARED]
        return {p.relative_to(ROOT.parents[2]).as_posix(): shared.sha(p) for p in files}

    def verify(self):
        self.public = shared.discover_public_base(ROOT)
        self.base = Path(self.args.base).resolve() if self.args.base else self.public
        self.lean = shared.executable(self.args.lean_bin, 'lean', 'Lean')
        self.lake = shared.executable(self.args.lake_bin,
            self.lean.parent / ('lake.exe' if os.name == 'nt' else 'lake'), 'Lake')
        for project in [ROOT, self.base, self.public]:
            if (project / 'lean-toolchain').read_text(encoding='utf-8-sig').strip() != shared.TOOLCHAIN:
                raise shared.VerificationError('Lean toolchain mismatch.')
        base_before = shared.base_snapshot(self.base)
        public_before = shared.base_snapshot(self.public)
        self.manifest = json.loads((self.base / 'lake-manifest.json').read_text(encoding='utf-8-sig'))
        if next(p['rev'] for p in self.manifest['packages'] if p['name'] == 'mathlib') != shared.MATHLIB:
            raise shared.VerificationError('Mathlib revision mismatch.')
        self.guards = self.snapshot()
        self.native_env = dict(os.environ)
        self.native_env.pop('LEAN_PATH', None)
        self.native_env.pop('LEAN_SRC_PATH', None)
        self.native_env['PATH'] = str(self.lean.parent) + os.pathsep + self.native_env.get('PATH', '')
        self.replacements += [(self.base, 'built-base'), (self.public, 'public-base'),
                              (self.lean.parent.parent, 'toolchain')]
        version = self.run([self.lean, '--version'], ROOT, self.native_env,
                           'version.txt', 'Lean version check failed.').strip()
        if '(version 4.35.0,' not in version:
            raise shared.VerificationError('Release Lean 4.35.0 is required.')
        deps_before = self.dependencies('before')
        self.run([self.lake, '--no-ansi', '--no-build', '--rehash', '--no-cache',
                  'build', '+GoldbachChowla.Analytic.SourceEffectiveFactors'], self.base, self.native_env,
                 'baseline-freshness.txt', 'Rebuild the pinned baseline before this supplement.')
        build_parent = Path(self.args.build_dir).resolve() if self.args.build_dir else ROOT / 'build'
        if build_parent == ROOT or shared.beneath(build_parent, ROOT / 'RestrictedParity'):
            raise shared.VerificationError('Build directory overlaps sources.')
        self.build = build_parent / ('verify-' + self.run_id)
        self.build.mkdir(parents=True, exist_ok=False)
        self.replacements.append((self.build, 'fresh-build'))
        self.libs = [self.build, self.base / '.lake/build/lib/lean',
                     *sorted((self.base / '.lake/packages').glob('*/.lake/build/lib/lean')),
                     self.lean.parent.parent / 'lib/lean']
        env = dict(self.native_env, LEAN_PATH=os.pathsep.join(map(str, self.libs)))
        own = sources()
        code = {m: shared.lean_code(p.read_text(encoding='utf-8')) for m, p in own.items()}
        for m, body in code.items():
            if shared.forbidden_tokens(body):
                raise shared.VerificationError('Forbidden source token in ' + m)
        external_imports = sorted({m for body in code.values() for m in shared.source_imports(body)
                                   if m not in own} | set(shared.AUDIT_IMPORTS))
        external_probe = self.logs / 'external-imports.lean'
        external_probe.write_text('\n'.join(['import ' + m for m in external_imports] +
            ['open Lean Elab Command', 'run_cmd do', '  let env := ← getEnv',
             '  for m in env.header.moduleNames do', '    logInfo m!"EXTERNAL {m}"']) + '\n', encoding='utf-8')
        out = self.run([self.lean, '-j1', '--root=' + str(ROOT.parent), external_probe],
                      ROOT, env, 'external-imports.txt', 'External imports failed.')
        external_modules = set(re.findall(r'EXTERNAL (\S+)', out))
        if not set(external_imports) <= external_modules:
            raise shared.VerificationError('Incomplete external import inventory.')
        baseline_imports = [m for m in external_modules
                            if m.split('.')[0] in ['GoldbachChowla', 'ErdosStraus']]
        for m in baseline_imports:
            relative = Path(*m.split('.')).with_suffix('.lean')
            if (not (self.public / relative).is_file()
                    or (self.public / relative).read_bytes() != (self.base / relative).read_bytes()):
                raise shared.VerificationError('Imported baseline source differs from public source: ' + m)
        artifacts = {m: shared.artifact_hashes(self.object(m)) for m in external_modules}
        records = []
        compiled = set()
        for m in MODULES:
            if any(dep in own and dep not in compiled for dep in shared.source_imports(code[m])):
                raise shared.VerificationError('Invalid source compilation order.')
            obj = self.build / Path(*m.split('.')).with_suffix('.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            self.run([self.lean, '-j1', '-o', obj, own[m].relative_to(ROOT).as_posix()],
                     ROOT, env, m + '.txt', 'Source compilation failed for ' + m)
            records.append({'module': m, 'source_sha256': shared.sha(own[m]),
                            'artifacts_sha256': shared.artifact_hashes(obj)})
            compiled.add(m)
            print(m + ' compiled', flush=True)
        probe = shared.audit_probe(MODULES, code).replace('`TypeIIDefects', '`RestrictedParity')
        audit = self.logs / 'declaration-audit.lean'
        audit.write_text(probe, encoding='utf-8')
        output = self.run([self.lean, '-j1', '--root=' + str(ROOT.parent), audit], ROOT, env,
                          'declarations.txt', 'Declaration audit failed.')
        names = re.findall(r'TYPEII_ENV_DECL (\S+) (\S+) private=(true|false)', output)
        types = shared.parse_types(output)
        axiom_rows = {n: sorted(x.strip() for x in a.split(',') if x.strip())
                      for n, a in re.findall(r'TYPEII_ENV_AXIOMS (\S+) \[([^\]]*)\]', output)}
        count = re.search(r'TYPEII_ENV_COUNT (\d+)', output)
        if (not count or int(count[1]) != len(names) or len(names) != len(types)
                or len(names) != len(axiom_rows) or 'sorryAx' in output
                or '⋯' in output or '…' in output):
            raise shared.VerificationError('Incomplete declaration audit.')
        terminals = ['GoldbachChowla.RestrictedParity.' + n for n in TERMINALS]
        if not set(terminals) <= set(types):
            raise shared.VerificationError('A required terminal was omitted.')
        if any(not set(a) <= shared.ALLOWED for a in axiom_rows.values()):
            raise shared.VerificationError('Unexpected logical dependency.')
        if set(re.findall(r'TYPEII_ENV_IMPORT (\S+)', output)) != external_modules | set(MODULES):
            raise shared.VerificationError('Audit imported an unguarded module.')
        if artifacts != {m: shared.artifact_hashes(self.object(m)) for m in external_modules}:
            raise shared.VerificationError('External artifacts changed during audit.')
        for row in records:
            obj = self.build / Path(*row['module'].split('.')).with_suffix('.olean')
            if row['artifacts_sha256'] != shared.artifact_hashes(obj):
                raise shared.VerificationError('A fresh artifact changed during audit.')
        if (self.guards != self.snapshot() or base_before != shared.base_snapshot(self.base)
                or public_before != shared.base_snapshot(self.public)):
            raise shared.VerificationError('Source changed during verification.')
        if deps_before != self.dependencies('after'):
            raise shared.VerificationError('Dependency revisions changed during verification.')
        self.result = dict(status='passed', scope=SCOPE, lean_version=version,
            mathlib_revision=shared.MATHLIB, module_count=len(MODULES),
            theorem_count=len(re.findall(r'TYPEII_ENV_THEOREM ', output)),
            audited_declaration_count=len(names), allowed_axioms=sorted(shared.ALLOWED),
            dependency_axiom_union=sorted({a for row in axiom_rows.values() for a in row}),
            native_imported_base_freshness_verified=True,
            imported_baseline_sources_match_public=True,
            imported_baseline_module_count=len(baseline_imports),
            source_unchanged=True, compiled_modules=records,
            required_terminals=terminals, declarations=[dict(module=m, name=n,
                private=p == 'true', type=types[n], axioms=axiom_rows[n]) for m,n,p in names],
            dependency_checks=deps_before, external_artifacts_sha256=artifacts,
            complete_Y_budget_proved=False, complete_goldbach_proof=False)

    def save(self):
        self.result.update(finished_utc=shared.now(), commands=self.commands,
                           verification_directory=self.logs.relative_to(ROOT.parent).as_posix())
        self.write_json(self.verification / 'verification.json', self.result)
        self.write_json(self.verification / 'source_manifest.json', dict(
            date='2026-12-06', scope=SCOPE, source_sha256=self.snapshot(),
            verification_passed=self.result['status'] == 'passed'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base')
    parser.add_argument('--lean-bin')
    parser.add_argument('--lake-bin')
    parser.add_argument('--build-dir')
    verifier = Verifier(ROOT, parser.parse_args())
    try:
        verifier.verify()
    except (shared.VerificationError, OSError, subprocess.SubprocessError, ValueError) as error:
        verifier.result = dict(status='failed', scope=SCOPE, reason=verifier.portable(str(error)))
    verifier.save()
    print(json.dumps({k: v for k, v in verifier.result.items()
                     if k in ['status', 'reason', 'module_count', 'theorem_count',
                              'audited_declaration_count', 'dependency_axiom_union']}, indent=2))
    return 0 if verifier.result['status'] == 'passed' else 1


if __name__ == '__main__':
    raise SystemExit(main())
