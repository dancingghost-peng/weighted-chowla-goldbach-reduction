# Scope of the actual-remainder verification

Date: **2026-12-05** (Asia/Shanghai).

The status and counts in [verification.json](verification.json) are authoritative for the recorded run. The [source manifest](source_manifest.json) binds its proof sources, verifier and shared verifier infrastructure. The supplement's [README](../README.md) and [paper-results note](../PAPER_RESULTS.md) distinguish the conditional formal theorem from its remaining analytic hypotheses.

## Source and artifact isolation

The verifier names thirteen owning modules explicitly: the five `RemainderClosure` modules and the eight included source, support, compression and finite-moment bridges. Ownership is determined by Lean's module index for each declaration, not by a declaration-name prefix. This includes declarations in different namespaces and private or generated declarations belonging to those modules.

Every owning source and its transitive TypeIIDefects/Fractional source dependency closure is compiled into a newly created output tree. Compilation order follows the parsed source import graph. Missing fresh sources are errors. Development supplement object directories are never added to `LEAN_PATH`; only the new output tree, the checked baseline libraries, pinned package libraries and selected Lean builtin library are used.

The external baseline must have the same 430 source filenames and identical source bytes as the public baseline. Lean 4.35.0, the Mathlib revision and all other dependency pins must match. Native Lake checks the baseline using `--no-build --rehash --no-cache`; this supplement does not rebuild that baseline or any GRH project.

The run guards public and built baseline sources, every selected supplementary source, toolchain/configuration files, both verifier scripts, all imported external module artifacts and generated fresh artifacts. Source, artifact, executable, dependency revision and tracked-source checks are repeated or compared after the audit. Generated reports use portable path labels rather than the machine's private runtime and checkout paths.

## Declaration audit

The audit imports modules normally, without `import all`, and inspects the full legacy environment with exporting disabled. It requires declarations to be present for every exact owning module. For every owned checked declaration it:

1. Prints the full type, rejecting pretty-printer omissions.
2. Calls `Lean.collectAxioms` and permits only `propext`, `Classical.choice` and `Quot.sound`.
3. Rejects unsafe or partial declarations.
4. Inspects all direct constants in the kernel type and value and rejects unsafe or partial dependencies.
5. Records ownership, theorem status, privacy, type, axiom set and safety result, and cross-checks all inventory counts.

Static source checks additionally reject forbidden placeholders and execution shortcuts. They supplement the checked-environment audit; a textual scan alone is not the proof check. The fresh TypeIIDefects/Fractional dependencies are rebuilt and artifact-guarded, while this run's whole-owned-declaration inventory concerns the thirteen new owning modules. Earlier audits retain their own distinct scopes.

## What the formal statements establish

The finite bridge identifies the actual complete core with a partner-indexed head-kernel sum and exactly one finite center. The full-domain head/tail relation includes the prime detector; equality of those kernels is used only on nonprime partner families.

The six payments are literal arithmetic sums with disjoint masks. The actual remainder is defined by subtracting those sums. The sharpened mass theorem concerns the actual signed arithmetic source and supplies coefficient `.23650126254228` with arbitrary positive epsilon.

Conditional closure internally supplies ordinary BV, tail and center estimates, then uses the paid upper bounds, actual remainder upper bound and a strict mass margin. The `.1159`, `.0544` and `.0279` routes explicitly require the stronger paper mass input. The `.1113`, `.0498` and `.0233` routes supply the sharpened formal mass internally but retain the analytic payment hypotheses. Literal five-/six-prime and three-prime-strip functions are formal objects; their small analytic prices remain premises.

The exact rational price sum and strict budget margins are formal arithmetic results. They do not prove any analytic payment estimate merely by defining its coefficient. The whole remainder estimate, an effective common threshold and coverage of an unspecified finite initial interval are not established by this audit. The finite-initial-interval assembly theorem explicitly assumes that interval's representations.

## Paper checks

The four scripts in `certificates/` check finite geometry, local factors, exact logarithmic certificates and source-mass arithmetic. Their associated paper arguments use sieve estimates, PNT and BV. Passing these finite scripts does not make the new analytic price, stronger paper mass or whole-remainder claims Lean theorems.
