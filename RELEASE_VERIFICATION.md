# Release verification

Updated: **2026-12-05**.

The native Lean 4.35.0 Lake build, rehashed artifact freshness check and complete checked-environment declaration audit passed for the original baseline `lean/` project. Every source hash in the [full audit](lean/audit/audit_result.json) matches a file distributed here. The [native build report](lean/audit/official_lake_build.json) covers its 430 project and vendored modules. The counts in the following table refer to that baseline, rather than the subsequently added supplement.

| Checked scope | Count |
| --- | ---: |
| Lean source modules | 430 |
| Project modules | 389 |
| Vendored modules | 41 |
| Public theorems | 46047 |
| All owned declarations | 47566 |
| Private owned declarations | 495 |

The declaration inventory includes public, private and generated declarations. Lean's public `collectAxioms` API checked each declaration's transitive dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Full types, exact terminal examples, pinned dependency revisions and tracked dependency-source cleanliness passed.

The [scope correspondence](lean/docs/FULL_MANUSCRIPT_ALIGNMENT.md) records the semantic review by logical labels and included Lean sources. The reviewed manuscript was aligned and compiled locally; its sources and separate working records are not distributed in this code-only repository. The engineering audit does not itself infer the `complete_paper_formalization` metadata flag.

The final declarations use one fixed proportional dyadic interior shell, actual finite-prefix centers, arbitrary fixed inverse-logarithmic precision, a discrete complementary tail and a direct certified one-sided arithmetic mass lower bound. Ordinary BV, mass and tail inputs are proved internally. At the same sufficiently large fixed cutoff, the `/30` reflected-core budget implies a `/5` prime-pair mass lower bound; the `/5` budget implies a `/30` mass lower bound.

The complete reflected-core budget remains an explicit open hypothesis. These are conditional Goldbach reductions.

## Supplemental verification: fractional prime marking

The [December 4 technical README](supplements/fractional-marking-20261204/README.md) explains the method and the local arithmetic result. Its [separate verification record](supplements/fractional-marking-20261204/verification/verification.json) covers 64 supplemental Lean modules, including the actual-cost terminal theorems with the fixed coefficient `0.0998957933` and the exact certificate plus arbitrary positive epsilon. The kernel recomputes the 4096-cell rational certificate.

This supplementary check is a source compilation, artifact/dependency freshness check, forbidden-placeholder scan, and transitive axiom check for the printed declarations. It is distinct from the baseline's complete inventory of every owned declaration. Its allowed axiom set is also `propext`, `Classical.choice` and `Quot.sound`. No combined whole-repository declaration count is inferred from these two different audits. The supplemental verifier builds all 64 modules from a separate output directory and preserves Lean 4.35 module sidecars.

## Supplemental verification: finite Type II defects

The [December 5 technical README](supplements/typeii-defects-20261205/README.md) records the finite scope and the outstanding analytic bridges. The [separate verification record](supplements/typeii-defects-20261205/verification/verification.json) reports a fresh isolated source build of all 9 modules and a complete checked-environment audit of all 160 owned declarations, including 127 theorems. No private declarations were present. Every full type was printed, every transitive axiom set was checked by `Lean.collectAxioms`, and owned unsafe/partial declarations or direct kernel dependencies were rejected. Only `propext`, `Classical.choice` and `Quot.sound` were used.

The verifier byte-compared all 430 baseline Lean sources with the built pinned base, checked dependency revisions and tracked-source cleanliness, ran native `lake --no-ansi --no-build --rehash --no-cache build GoldbachChowla`, and guarded the artifacts of all 6063 external imported modules plus fresh supplementary artifacts before and after verification. All guards passed. The [source manifest](supplements/typeii-defects-20261205/verification/source_manifest.json) records the exact checked source, toolchain and verifier bytes. Baseline and older supplemental declaration counts retain their separate scopes.

These statements include the actual signed finite Type II kernel, its exact low/high product split, square defects, genuine divisor weights, weighted projection and complete rough-divisor aggregation. The support-cardinality estimate remains an explicit premise of the finite main-scale implication. The new analytic support count, low-product application and full `0.0733998821` signed remainder budget are not proved by this supplement.

**GPT and Claude carried out a substantial part of the mathematical derivations in this paper.** This contribution concerns the mathematical development and is acknowledged separately from the formal verification evidence.

Published evidence has undergone only transparent presentation changes: host-specific locations were replaced by repository-relative paths or standard executable names, and unpublished-manuscript file inventories were omitted. Mathematical source bytes, source hashes, module/declaration inventories, theorem results and pass/fail values are preserved. Hashes of normalized logs and their containing reports were recomputed. [PUBLIC_EXPORT.json](PUBLIC_EXPORT.json) records both original and published digests for transformed evidence, without host locations.

The [baseline README check](lean/audit/readme_review.json), [December 4 documentation check](supplements/fractional-marking-20261204/verification/documentation_check.json) and [historical public reference check](PUBLIC_REFERENCE_CHECK.json) retain their original scopes. The [current documentation check](RESEARCH_DOCUMENTATION_CHECK_20261205.json) covers the updated public Markdown links and Type II documentation. The [file manifest](FILES_SHA256.json) binds every distributed file except itself. Git attributes preserve exact bytes. [Third-party notices](THIRD_PARTY_NOTICES.md) retain upstream URLs and licenses. Lean, Lake and locked dependencies are standard reproducibility requirements; their build caches and installed runtimes are not bundled.
