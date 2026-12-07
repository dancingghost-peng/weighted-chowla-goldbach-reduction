# Weighted Chowla Goldbach reduction: Lean project

Updated: **2026-12-04**.

This is the Lean 4.35.0 project for the [repository](../README.md). The reviewed manuscript's TeX sources are retained locally. Ordinary estimates are proved internally. Both final declarations in [WeightedReflectionReduction.lean](GoldbachChowla/Assembly/WeightedReflectionReduction.lean) retain only the explicit reflected-core budget at the same fixed cutoff.

| Core budget | Positive prime-pair mass |
| --- | --- |
| `actualCore <= actualBudget / 30` | `primePairMass >= mainScale / 5` |
| `actualCore <= actualBudget / 5` | `primePairMass >= mainScale / 30` |

The [full manuscript alignment](docs/FULL_MANUSCRIPT_ALIGNMENT.md) covers all sections and named results. The scope is one fixed proportional interior shell, arbitrary fixed inverse-logarithmic precision, finite prefix centers, discrete tail sums and a certified arithmetic mass lower bound.

**Baseline verification: passed.** The original 430-module project, including 46,047 public theorems and 47,566 owned declarations, passed the source build, freshness and complete declaration-audit checks. These records apply to the baseline project. The [64-module fractional-marking supplement](../supplements/fractional-marking-20261204/README.md) has a separate verifier and [verification record](../supplements/fractional-marking-20261204/verification/verification.json). See the [release verification](../RELEASE_VERIFICATION.md).

With the pinned Lean and Lake on `PATH`, run from this directory:

```sh
lake exe cache get
python scripts/official_build.py
python scripts/audit.py --build-report audit/official_lake_build.json
python scripts/check_readme.py
```

Use `--lean-bin` and `--lake-bin` with the build driver, or `--bin` with the audit, to select an installed runtime when needed. The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json) fix the versions. The build covers the owned sources in the current checkout; the [audit method](docs/AuditMethod.md) checks full types and axiom dependencies of public, private and generated project declarations.

The supported baseline build, audit and README-check scripts are all included in `scripts/`. They do not enumerate the separate supplement. After the baseline is built, run its verifier from the repository root:

```sh
python supplements/fractional-marking-20261204/lean/verify_fractional.py --jobs 3
```

The supplement records the methods, date and results in its technical README. Its terminal theorems bound the explicitly defined local three-prime cost by the exact certificate plus any fixed positive tolerance, and by the fixed eventual coefficient `0.0998957933`. The complete reflected-core budget is still open.

**GPT and Claude carried out a substantial part of the mathematical derivations in this paper.** This contribution is separate from the formal verification evidence.

See [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md) for attribution and retained licenses. The reflected-core budget remains an open mathematical hypothesis of this conditional reduction.

This public repository distributes Lean code, its supporting documentation and verification evidence. The reviewed manuscript sources are not distributed.
