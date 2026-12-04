# Dependency-closure audit

Updated: 2026-12-04.

The source build uses the unmodified native Lean 4.35.0 Lake executable.
`scripts/official_build.py` constructs the complete local source import DAG,
including the reverse-importing `GoldbachChowla.Audit` tooling module and the
vendored `ErdosStraus` library. It rejects any source missing from the combined
root and Audit closure. Native aggregate `--no-build --rehash --no-cache`
probes identify stale frontier modules whose imports are current; those
modules are built in batches of at most two before the next probe. Their
imports were established current by the probe, so only the selected source
targets can need compilation. A global process monitor rejects more than
two concurrent Lean compiler processes; each compiler uses one thread.
A normal aggregate
native build and a final rehashed freshness check must both succeed. The
script never manufactures or rewrites Lake trace/cache metadata. Its report
distinguishes targets actually rebuilt from those already current.

The additional axiom audit enumerates every checked-environment declaration
owned by every project or vendored source module, including definitions,
private declarations and generated auxiliaries. It uses Lean 4.35.0's public
`Lean.collectAxioms` API for each declaration. This official API obtains the
transitive axiom dependencies of the declaration's type and value. Its
imported axiom extension is produced by the native compiler when serializing
modules; the audit does not call private implementation functions or depend
on the obsolete `CollectAxioms.State.visited` field.

The audit rejects any declaration whose returned axiom list contains an
axiom other than `propext`, `Classical.choice` or `Quot.sound`. It also rejects
unsafe owned declarations and unclassified partial declarations. Lean 4.35
automatically generates a partial runtime companion named `_unsafe_rec` for
some safe recursive definitions. A companion is accepted only when the
native `Compiler.isUnsafeRecName?` and `Compiler.LCNF.getDeclInfo?` APIs select
it for a safe, total kernel definition in the same source module, with
identical type and universe parameters. Its runtime role and original
definition are recorded, and its type and axiom dependencies are checked
like every other owned declaration. The classifier does not accept a name
suffix alone or an explicitly unsafe companion.

For every safe owned declaration, the audit also checks all constants in
its kernel type and value, rejecting dependencies on unsafe or partial
implementations. The kernel's total recursive definition remains the
logical proof input; the compiler's runtime companion is separately
inventoried. A nested-comment-aware source scan rejects source-written
`unsafe`, `partial`, placeholders, additional axioms, `native_decide` and
execution overrides. These source scans complement the checked-environment
audit and prevent explicit runtime replacements from entering this narrow
compiler-generated classification.

The JSON `declarations` entries contain the exact per-declaration `axioms`
lists returned by `Lean.collectAxioms`. `dependency_axiom_union` records their
union. Public theorems are discovered from checked `ConstantInfo.thmInfo`
entries, not regular-expression guesses at namespace nesting. Every owned
declaration must have a full elaborated type in the output; pretty-printer
omission marks are rejected. Exact-type examples additionally check the
unconditional prefix-BV endpoints and both final budget reductions.

All Git dependencies must have their complete manifest revision checked out
with clean tracked source. Lean version, source/import coverage and hashes
are checked. `--build-report audit/official_lake_build.json` may reuse a
passed native source-build report only when its coverage and source hashes
still match; a new aggregate rehashed freshness probe remains mandatory.
`--skip-build` without matching source-build evidence yields only
`existing_artifacts_checked`, never a source-compilation claim. Source hashes must remain unchanged throughout the axiom audit.

This engineering audit concerns the implemented source snapshot. The final
actual reductions internally discharge ordinary source BV and certified
one-sided mass; their displayed reflected-core budget remains a hypothesis
at the same fixed cutoff. The [scope correspondence](FULL_MANUSCRIPT_ALIGNMENT.md) separately records
the semantic review of the aligned mathematical statements. The engineering
audit retains
`complete_paper_formalization: false` rather than inferring it from compilation.
