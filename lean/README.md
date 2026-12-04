# Weighted Chowla Goldbach reduction: Lean project

Updated: **2026-12-04**.

This is the Lean 4.35.0 project for the [repository](../README.md). The reviewed manuscript's TeX sources are retained locally. Ordinary estimates are proved internally. Both final declarations in [WeightedReflectionReduction.lean](GoldbachChowla/Assembly/WeightedReflectionReduction.lean) retain only the explicit reflected-core budget at the same fixed cutoff.

| Core budget | Positive prime-pair mass |
| --- | --- |
| `actualCore <= actualBudget / 30` | `primePairMass >= mainScale / 5` |
| `actualCore <= actualBudget / 5` | `primePairMass >= mainScale / 30` |

The [full manuscript alignment](docs/FULL_MANUSCRIPT_ALIGNMENT.md) covers all sections and named results. The scope is one fixed proportional interior shell, arbitrary fixed inverse-logarithmic precision, finite prefix centers, discrete tail sums and a certified arithmetic mass lower bound.

**Release verification: passed.** All 430 Lean source modules, 46,047 public theorems and 47,566 owned declarations passed the source build, freshness and axiom checks. See the [release verification](../RELEASE_VERIFICATION.md).

With the pinned Lean and Lake on `PATH`, run from this directory:

```sh
lake exe cache get
python scripts/official_build.py
python scripts/audit.py --build-report audit/official_lake_build.json
python scripts/check_readme.py
```

Use `--lean-bin` and `--lake-bin` with the build driver, or `--bin` with the audit, to select an installed runtime when needed. The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json) fix the versions. The build includes all 430 local sources; the [audit method](docs/AuditMethod.md) checks full types and axiom dependencies of public, private and generated project declarations.

The supported build, audit and README-check scripts are all included in `scripts/`.

**GPT and Claude carried out a substantial part of the mathematical derivations in this paper.** This contribution is separate from the formal verification evidence.

See [THIRD_PARTY_NOTICES.md](../THIRD_PARTY_NOTICES.md) for attribution and retained licenses. The reflected-core budget remains an open mathematical hypothesis of this conditional reduction.

This public repository distributes Lean code, its supporting documentation and verification evidence. The reviewed manuscript sources are not distributed.
