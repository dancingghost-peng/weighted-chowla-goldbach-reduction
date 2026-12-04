# Binary Goldbach via a One-Sided Weighted Chowla Bound

Updated: **2026-12-04**.

This repository contains the Lean formalization and verification materials for a conditional reduction of binary Goldbach to an explicit one-sided weighted reflected-correlation budget. Ordinary distribution, arithmetic mass and tail estimates are supplied internally by proved theorems. The reflected-core budget remains the stated open hypothesis.

**Release verification: passed.** All 430 Lean source modules, 46,047 public theorems and 47,566 owned declarations passed the source build, freshness and axiom checks. See the [release verification](RELEASE_VERIFICATION.md).

## Mathematical scope

Fix one proportional interior shell $J_N=(\alpha N,\beta N]$, where $0<\alpha<\beta<1$ and $\beta\le 2\alpha$. Write $\mathfrak S(N)$ for the actual Goldbach singular series, $\mathcal B_J(N)$ for the nonnegative wheel budget, $\mathcal C_H(N)$ for the complete centered reflection core, and $R_{\mathbb P,J}(N)$ for the ordered logarithmically weighted prime-pair mass.

A sufficiently large fixed cutoff exponent is chosen before $N$ tends to infinity through even integers. At that same cutoff, the two formal conclusions are:

| Eventual reflected-core hypothesis | Eventual conclusion |
| --- | --- |
| $\mathcal C_H(N)\le \mathcal B_J(N)/30$ | $R_{\mathbb P,J}(N)\ge \mathfrak S(N)|J_N|/5>0$ |
| $\mathcal C_H(N)\le \mathcal B_J(N)/5$ | $R_{\mathbb P,J}(N)\ge \mathfrak S(N)|J_N|/30>0$ |

Both imply a Goldbach representation under the displayed hypothesis. The final declarations in [WeightedReflectionReduction.lean](lean/GoldbachChowla/Assembly/WeightedReflectionReduction.lean) are:

- `GoldbachChowla.goldbach_mass_of_one_thirtieth_weighted_reflection_budget`;
- `GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget`.

They take a `Shell`, establish a cutoff threshold, then quantify over fixed parameters and the same-parameter core budget. They require no caller-supplied ordinary BV, mass, tail or ledger bound.

## Manuscript and proof correspondence

The locally reviewed manuscript uses the proved single-shell range, arbitrary fixed inverse-logarithmic precision, actual finite-prefix centers, a discrete triangular tail and the certified one-sided arithmetic mass bound. Its TeX sources are excluded from this public code release. The [full alignment](lean/docs/FULL_MANUSCRIPT_ALIGNMENT.md) maps all 55 labels and 11 numbered results to Lean, records endpoint and quantifier conventions, and lists the scope adjustments. The correspondence uses logical statement labels and references only included Lean files.

The proof constructs the actual signed rough source, proves the finite reflection identities, certifies five loss integrals, reconstructs arithmetic loss by sorted prime tuples, proves actual maximal-prefix BV and the tail application, then closes the certified one-sided ledger. The density used in closure is `2925995311963 / 12500000000000`. The arithmetic mass lower bound is proved directly.

## Reproduce the verification

Pinned versions: **Lean 4.35.0** and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. All dependency commits are locked in [lake-manifest.json](lean/lake-manifest.json).

The verification scripts require Python 3.9 or later and Git.

From `lean/`, with the pinned `lean` and `lake` on `PATH`:

```sh
lake exe cache get
python scripts/official_build.py
python scripts/audit.py --build-report audit/official_lake_build.json
python scripts/check_readme.py
```

For an external runtime, the build accepts `--lean-bin` and `--lake-bin`; the audit accepts `--bin` pointing to its executable directory. The build uses the unmodified native Lake CLI, rebuilds stale modules in dependency order, and ends with an aggregate build and rehashed freshness check. It covers all 430 local sources, including vendored sources and the separate audit module.

The [audit method](lean/docs/AuditMethod.md) checks every project-owned declaration in the elaborated environment, including private and generated declarations, prints full types, and inspects axiom dependencies with Lean's public API. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Dependency revisions, tracked-source cleanliness and unchanged source hashes are checked.

- [Official Lake build](lean/audit/official_lake_build.json)
- [Complete declaration audit](lean/audit/audit_result.json)
- [README link check](lean/audit/readme_review.json)

The three supported verification scripts are included in this repository. The scope guide distinguishes explanatory prose from formal statements.

## AI contribution

**GPT and Claude carried out a substantial part of the mathematical derivations in this paper.** Their contribution is explicitly acknowledged as part of the mathematical development. Lean build and axiom-audit results are recorded separately above.

## Third-party sources

[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) lists the vendored Bombieri-Vinogradov and prime Mertens proofs, provenance, compatibility edits and retained Apache 2.0 licenses. Historical independent-build records preserve their original scope and dates. Mathlib and its dependencies retain their respective licenses.

Build caches, local runtimes, Python bytecode and Git metadata are excluded. [FILES_SHA256.json](FILES_SHA256.json) binds the released files after verification and source freeze.

This public repository distributes Lean code, its supporting documentation and verification evidence. The reviewed manuscript sources are not distributed.
