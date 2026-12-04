# Release verification

Updated: **2026-12-04**.

The native Lean 4.35.0 Lake build, rehashed artifact freshness check and complete checked-environment declaration audit passed for this code snapshot. Every source hash in the [full audit](lean/audit/audit_result.json) matches a file distributed here. The [native build report](lean/audit/official_lake_build.json) covers all 430 project and vendored modules.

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

**GPT and Claude carried out a substantial part of the mathematical derivations in this paper.** This contribution concerns the mathematical development and is acknowledged separately from the formal verification evidence.

Published evidence has undergone only transparent presentation changes: host-specific locations were replaced by repository-relative paths or standard executable names, and unpublished-manuscript file inventories were omitted. Mathematical source bytes, source hashes, module/declaration inventories, theorem results and pass/fail values are preserved. Hashes of normalized logs and their containing reports were recomputed. [PUBLIC_EXPORT.json](PUBLIC_EXPORT.json) records both original and published digests for transformed evidence, without host locations.

The [README check](lean/audit/readme_review.json) and [public reference check](PUBLIC_REFERENCE_CHECK.json) verify repository-contained references. The [file manifest](FILES_SHA256.json) binds every distributed file except itself. Git attributes preserve exact bytes. [Third-party notices](THIRD_PARTY_NOTICES.md) retain upstream URLs and licenses. Lean, Lake and locked dependencies are standard reproducibility requirements; their build caches and installed runtimes are not bundled.
