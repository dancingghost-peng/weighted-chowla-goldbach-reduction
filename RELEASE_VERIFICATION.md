# Release verification

Updated: **2026-12-06**.

The [restricted-compensation supplement](supplements/restricted-parity-20261206/README.md) has its own [fresh-build and declaration-audit report](supplements/restricted-parity-20261206/verification/verification.json). Its four modules cover the finite incidence obstruction, the actual-source support bridge, signed-compensation constraints and the conditional dyadic energy criterion. The [scope correspondence](supplements/restricted-parity-20261206/SCOPE.md) identifies the remaining analytic steps. The baseline counts below retain their original scope.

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

## Supplemental verification: actual Type II bridges

The current [technical README](supplements/typeii-defects-20261205/README.md) and [scope audit](supplements/typeii-defects-20261205/verification/FORMAL_SCOPE_AUDIT.md) state the original-source geometry, exact low/high coefficients, complete canonical low-product payout and remaining global budget. The [current verification](supplements/typeii-defects-20261205/verification/verification.json) freshly rebuilt 23 TypeIIDefects modules and 11 required Fractional source dependencies. All 432 owned declarations, including 368 theorems and 0 private declarations, were audited with full types, transitive `Lean.collectAxioms` dependencies and direct kernel safety checks. Only the standard three axioms occurred.

The actual support count has no `hcard` premise on the specified fixed-power integer rectangles. The complete canonical low-product payout and its dyadic aggregation use the original source, literal finite center, proved BV/GY inputs and all shared-prime corrections; they do not assume the desired smallness. Support estimates are applied before model subtraction. No residual sparsity, full reflected-core budget or unconditional Goldbach conclusion is asserted.

The native baseline freshness check and source-byte comparison passed for all 430 owned baseline sources. The 6063 external imported modules and all freshly compiled artifacts were hash-guarded before and after, along with selected dependency sources and pinned revisions. The [source manifest](supplements/typeii-defects-20261205/verification/source_manifest.json) binds the final proof and verifier bytes.

The initial nine-module finite release at source commit `23973ddc4dcc665535abce96b3c2539afe4231be` retains its [historical run record](supplements/typeii-defects-20261205/verification/20261204T184620Z-762a552a2a/result.json) (160 declarations, 127 theorems). It is not substituted for the expanded current audit. Baseline and older Fractional counts retain their own scopes.

## Supplemental verification: actual remainder closure

The [dated technical README](supplements/remainder-closure-20261205/README.md) and [coverage ledger](supplements/remainder-closure-20261205/paper/R_COVERAGE_AND_GAPS.md) distinguish proved finite/source results, paper analytic estimates and open remainder bounds. The [fresh verifier](supplements/remainder-closure-20261205/lean/verify_remainder.py) compiles this supplement and its required checked-in Type II and Fractional dependencies in an isolated output directory, verifies the pinned baseline's source bytes and native artifact freshness, and audits every declaration owned by the thirteen specified modules, including private and generated declarations. Its [report](supplements/remainder-closure-20261205/verification/verification.json) and [source manifest](supplements/remainder-closure-20261205/verification/source_manifest.json) record the actual result and scope.

The new audit passed: **13 owning modules, 344 owned declarations, 280 theorems and 40 private declarations**. It also freshly rebuilt 23 required dependency modules (12 Type II and 11 Fractional). Only `propext`, `Classical.choice` and `Quot.sound` occurred; source, imported-artifact and tool hash guards passed.

The formal interfaces keep the original source and cutoff, prove the complete finite core-to-partner-sum identity with its single center, and instantiate the ordinary BV/tail analysis internally. The sharpened actual source mass is proved. The six analytic prices, optional F5/F6 and D3-strip prices, stronger paper mass and residual upper estimates remain explicit premises in the corresponding terminals. Neither the full remainder bound nor an unconditional Goldbach theorem is claimed. An eventual conclusion also needs a verified finite initial interval to establish every even integer at least four. The baseline and earlier supplement counts above are unchanged.

The four [finite certificates](supplements/remainder-closure-20261205/certificates/) check the tent geometry, local-factor envelope, stronger source-mass integral constants and rational budgets. They do not certify analytic BV, PNT or asymptotic sieve arguments. The [public-release checker](supplements/remainder-closure-20261205/verify_public_release.py) separately checks documentation links and portable paths and refreshes the distributed-file manifest.

**GPT and Claude carried out a substantial part of the mathematical derivations in this paper.** This contribution concerns the mathematical development and is acknowledged separately from the formal verification evidence.

Published evidence has undergone only transparent presentation changes: host-specific locations were replaced by repository-relative paths or standard executable names, and unpublished-manuscript file inventories were omitted. Mathematical source bytes, source hashes, module/declaration inventories, theorem results and pass/fail values are preserved. Hashes of normalized logs and their containing reports were recomputed. [PUBLIC_EXPORT.json](PUBLIC_EXPORT.json) records both original and published digests for transformed evidence, without host locations.

The [baseline README check](lean/audit/readme_review.json), [December 4 documentation check](supplements/fractional-marking-20261204/verification/documentation_check.json) and [historical public reference check](PUBLIC_REFERENCE_CHECK.json) retain their original scopes. The [current documentation check](RESEARCH_DOCUMENTATION_CHECK_20261205.json) covers the selected public Markdown links and portable paths in the new remainder supplement. The [file manifest](FILES_SHA256.json) binds every distributed file except itself. Git attributes preserve exact bytes. [Third-party notices](THIRD_PARTY_NOTICES.md) retain upstream URLs and licenses. Lean, Lake and locked dependencies are standard reproducibility requirements; their build caches and installed runtimes are not bundled.
