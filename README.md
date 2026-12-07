# Binary Goldbach via a One-Sided Weighted Chowla Bound

Updated: **2026-12-06** (Asia/Shanghai).

This repository contains the Lean formalization and verification materials for a conditional reduction of binary Goldbach to an explicit one-sided weighted reflected-correlation budget. Ordinary distribution, arithmetic mass and tail estimates are supplied internally by proved theorems. The reflected-core budget remains the stated open hypothesis.

**Baseline verification: passed.** The original 430-module `lean/` project, including 46,047 public theorems and 47,566 owned declarations, retains its source-build, freshness and complete declaration-audit evidence. The supplements are checked separately; the baseline audit does not cover their additional sources. See the [release verification](RELEASE_VERIFICATION.md).

## Reflected Goldbach Lean extensions

The [code scope and replay instructions](lean/docs/ReflectedExtensions.md) cover the variable budget, full-source Vaughan split, rough-partner interface and Y-window certificates. The [complete low-product interface](supplements/complete-low-product-20261207/README.md) connects the existing Vaughan estimate to the original rectangles and their dyadic prime family.



The [new research supplement](supplements/grh-parity-obstruction-20261206/README.md) proves a finite reflected discrepancy theorem in Lean. One common nonnegative weight can match a prescribed polynomial-size family of one-variable prime observations at square-root precision and vanish at a specified Goldbach target. The [research paper](supplements/grh-parity-obstruction-20261206/PAPER.md) extends the model to separated targets and gives the conditional GRH comparison for their neighborhoods. It records the scope of the obstruction and the revised N7–N9 screening rules. The exact phased prime correlation remains open.

## Restricted compensation and dyadic energy supplement

The [December 6 supplement](supplements/restricted-parity-20261206/README.md) formalizes the finite obstruction to hiding one-sided prime deletion by reducing the actual composite-source loss. The bridge derives two short prime divisors from the original source's squarefree, rank and roughness properties, under an explicit logarithmic cutoff. The supplement also proves quantitative signed-compensation constraints and the finite dyadic one-sided energy criterion, including eight `.9552` moment-length certificates. Its [scope correspondence](supplements/restricted-parity-20261206/SCOPE.md) identifies the remaining paper analytic inputs and the open local Y-window estimate.

## Current research route: 2026-12-05

The [current technical README](RESEARCH_README_20261205.md) states the conditional Goldbach theorem and the remaining arithmetic step. The new [actual-remainder closure supplement](supplements/remainder-closure-20261205/README.md) connects an upper estimate for the literal remainder to eventual prime-pair positivity, with ordinary BV, finite centers and tails supplied by the existing actual-source results. It keeps the original source, shell, unit condition and fixed cutoff.

For the actual finite split $\mathcal C_H=R+\operatorname{Paid}_6$, the conditional assembly uses the exact six-price limsup coefficient $a_u=0.12517027256355787\ldots$. The sharpened formal arithmetic mass $0.23650126254228$ supports the sufficient target $R\le0.1113\,\mathfrak S(N)|J_N|/\log N$. With the stronger **paper mass input** $0.2411562777535514\ldots$, the sufficient target is $R\le0.1159\,\mathfrak S(N)|J_N|/\log N$. The six analytic prices and the final upper estimate for $R$ remain explicit proof obligations where they have not been independently formalized. Neither remainder bound is currently proved.

The [paper-results note](supplements/remainder-closure-20261205/PAPER_RESULTS.md) describes the source roughness and sharp height, complete Möbius fibers, the complementary tent integral, uniform small-prime endpoints and whole-partner BV. Paper bounds pay a five-prime family at `0.008` and the whole specified six-prime family at `0.0535`. Removing their actual signed contributions leaves sufficient residual targets `0.0498` or `0.0544`. A further actual three-prime strip with least exponent in `[.319,.32)` has paper positive-cost price `0.0265`, leaving sufficient targets `0.0233` or `0.0279` for the further residual. Its prime-source credit is retained. All these whole residual estimates remain open. The rounded total `0.1254` cannot be used with `0.1159`, and the narrow margins require arbitrarily small asymptotic errors rather than a mandatory fixed `0.0001` ledger loss.

The earlier [actual Type II bridge supplement](supplements/typeii-defects-20261205/README.md) contains 23 verified Lean modules. The actual one-root sieve discharges the support-count premise on fixed-positive-power integer rectangles; the signed single-box main-scale bound and the complete canonical low-product payout, including its dyadic aggregation, are proved. Its [separate verification](supplements/typeii-defects-20261205/verification/verification.json) audits all 432 owned declarations. A single-box `O(N / log N)` estimate does not supply the required small global signed constant. The older `0.0733998821` target belongs to its own research ledger and normalization; it is not the current same-$R$ target above.

## Fractional prime marking supplement: 2026-12-04

The [new technical README](supplements/fractional-marking-20261204/README.md) records the date, methods, proof route and results for a specified three-prime by three-prime arithmetic cost. Continuous fractional marking, a two-sided affine parameterization, an optimized Selberg sieve, uniform correction moments and an exact 4096-cell integral certificate give

$$
C_s(N)\le(\kappa_{64}+\varepsilon)\frac{\mathfrak S(N)|J_N|}{\log N},\qquad
\kappa_{64}=\frac{199791586544453}{2000000000000000},
$$

for every fixed shell, every fixed $\varepsilon>0$, and all sufficiently large even $N$. A separate eventual bound uses the fixed coefficient $0.0998957933$. The [64 supplemental Lean modules](supplements/fractional-marking-20261204/lean/Fractional/) and their [separate verification record](supplements/fractional-marking-20261204/verification/verification.json) establish this local cost estimate. The complete reflected-core budget remains open.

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

They take a `Shell`, establish a cutoff threshold, then quantify over fixed parameters and the same-parameter core budget. They require no caller-supplied ordinary BV, mass, tail or ledger bound. The newer remainder supplement supplies a separate conditional path from the actual paid terms and a strict remainder margin; it does not prove the baseline core hypothesis by assumption-free estimates.

All these conclusions concern sufficiently large even integers. Goldbach for every even integer at least four also requires the finite initial interval below a valid common threshold.

## Manuscript and proof correspondence

The reviewed baseline manuscript uses the proved single-shell range, arbitrary fixed inverse-logarithmic precision, actual finite-prefix centers, a discrete triangular tail and the certified one-sided arithmetic mass bound. Its TeX sources are excluded from this public code release. The [baseline alignment](lean/docs/FULL_MANUSCRIPT_ALIGNMENT.md) maps its 55 labels and 11 numbered results to Lean, records endpoint and quantifier conventions, and lists the scope adjustments. This is the original manuscript scope. The local manuscript's December 5 remainder update has the separate module correspondence and proof-status distinctions in the [current supplement](supplements/remainder-closure-20261205/README.md). The correspondence uses logical statement labels and references only included Lean files.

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

For an external runtime, the build accepts `--lean-bin` and `--lake-bin`; the audit accepts `--bin` pointing to its executable directory. The build uses the unmodified native Lake CLI, rebuilds stale modules in dependency order, and ends with an aggregate build and rehashed freshness check. It covers the 430 baseline sources, including vendored sources and the separate audit module. The fractional-marking [verification script](supplements/fractional-marking-20261204/lean/verify_fractional.py) and the actual Type II bridge [verification script](supplements/typeii-defects-20261205/lean/verify_typeii.py) build their respective supplements; follow each technical README.

The [audit method](lean/docs/AuditMethod.md) checks every project-owned declaration in the elaborated environment, including private and generated declarations, prints full types, and inspects axiom dependencies with Lean's public API. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Dependency revisions, tracked-source cleanliness and unchanged source hashes are checked.

- [Official Lake build](lean/audit/official_lake_build.json)
- [Complete declaration audit](lean/audit/audit_result.json)
- [Baseline README link check](lean/audit/readme_review.json)
- [December 4 English documentation check](supplements/fractional-marking-20261204/verification/documentation_check.json)
- [Current public Markdown check](RESEARCH_DOCUMENTATION_CHECK_20261205.json)

The three supported baseline verification scripts are included in this repository. Each supplement has its own additional verifier. The scope guide distinguishes explanatory prose from formal statements.

## AI contribution

**GPT and Claude carried out a substantial part of the mathematical derivations in this paper.** Their contribution is explicitly acknowledged as part of the mathematical development. Lean build and axiom-audit results are recorded separately above.

## Third-party sources

[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) lists the vendored Bombieri-Vinogradov and prime Mertens proofs, provenance, compatibility edits and retained Apache 2.0 licenses. Historical independent-build records preserve their original scope and dates. Mathlib and its dependencies retain their respective licenses.

Build caches, local runtimes, Python bytecode and Git metadata are excluded. [FILES_SHA256.json](FILES_SHA256.json) binds the released files after verification and source freeze.

This public repository distributes Lean code, its supporting documentation and verification evidence. The reviewed manuscript sources are not distributed.
