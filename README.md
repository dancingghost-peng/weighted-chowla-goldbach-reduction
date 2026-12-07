# Binary Goldbach via a One-Sided Weighted Chowla Bound

**Updated December 7, 2026.**

This repository contains Lean code and verification records for a pointwise conditional reduction of binary Goldbach. For each sufficiently large even target, the reduction compares an arithmetic mass lower bound with the cost of the complete reflected Möbius sum. Lean constructs the actual signed rough source and proves the ordinary maximal-prefix Bombieri–Vinogradov estimate, the arithmetic mass lower bound, and the complementary tail estimate. The complete reflected-core budget is the open arithmetic premise.

## Main reduction

Fix a proportional interior shell $J_N=(\alpha N,\beta N]$ with $0<\alpha<\beta<1$ and $\beta\le 2\alpha$. Write $\mathfrak S(N)$ for the Goldbach singular series, $P_J(N)=\mathfrak S(N)|J_N|$ for the main scale, $\mathcal B_J(N)$ for the wheel budget, $\mathcal C_H(N)$ for the complete centered reflected core, and $R_{\mathbb P,J}(N)$ for the ordered logarithmically weighted prime-pair mass in the shell. Choose the cutoff exponent once, sufficiently large, and use the same fixed parameters in the hypothesis and conclusion.

| Hypothesis for every sufficiently large even $N$ | Conclusion for every sufficiently large even $N$ |
| --- | --- |
| $\mathcal C_H(N)\le \mathcal B_J(N)/30$ | $R_{\mathbb P,J}(N)\ge P_J(N)/5>0$ |
| $\mathcal C_H(N)\le \mathcal B_J(N)/5$ | $R_{\mathbb P,J}(N)\ge P_J(N)/30>0$ |

The two implications are formalized as `goldbach_mass_of_one_thirtieth_weighted_reflection_budget` and `goldbach_of_one_fifth_weighted_reflection_budget`. Each yields a Goldbach representation at every even target in its eventual range. [Baseline reduction](lean/GoldbachChowla/Assembly/WeightedReflectionReduction.lean)

The sharpened mass certificate gives the variable-budget theorem. Fix $b\ge 0$ and $\kappa>0$ with $b+\kappa<0.23650126254228$. An eventual bound $\mathcal C_H(N)\le b\mathcal B_J(N)$ gives $R_{\mathbb P,J}(N)\ge\kappa P_J(N)>0$ eventually. A result for every even integer at least four would also require verification of the initial interval below a valid threshold. [Variable-budget theorem](lean/GoldbachChowla/Assembly/WeightedReflectionMargin.lean)

## Arithmetic interfaces

- **Centered Vaughan identity.** The exact split includes the prime-power correction and connects the complete centered bilinear term to the original core. The terminal at $U=V=\lfloor N^{0.249}\rfloor$ takes the three estimates in the Lean predicate `PaperOrdinaryEstimates` and a lower bound for the complete centered bilinear term. The fixed bilinear loss $0.2031P_J(N)$, together with an ordinary short-term allowance of $P_J(N)/50000$, gives the prime-pair mass lower bound $P_J(N)/30$. [Vaughan reduction](lean/GoldbachChowla/Assembly/ReflectedVaughanBII.lean)
- **Rough partners.** At $z=N^{11/50}$ in the shell $(N/3,N/2]$, Lean proves the squareful correction and restores the partner logarithm. Given a lower coefficient $a$ for total rough mass, an upper coefficient $b$ for rank-three mass, and an upper coefficient $m$ for signed Möbius mass, any positive $\eta$ with $2\eta<a-2b-m$ gives the eventual lower bound $\eta P_J(N)$. The three mass estimates are hypotheses at scale $P_J(N)/\log N$. [Rough-partner reduction](lean/GoldbachChowla/Assembly/RoughPartnerBudget.lean)
- **Y window.** The library collects finite actual-source certificates, detector and grid identities, marked sieve algebra, and budget implications. The analytic reflected costs and the uniform remainder bound enter as hypotheses. [Y-window modules](lean/GoldbachChowla/Reflection/YWindow.lean)
- **Unified endpoint.** On $1\le n<N$, Lean rewrites the divisibility endpoint of $\Lambda(n)\mu(N-n)$ as a common residue class, proves vanishing at prime-square moduli, and extracts the exact center from the short sum. The weighted absolute budget gives a finite lower bound given the analytic prime-pair error estimate and the reflected budget bound. [Endpoint budget](lean/GoldbachChowla/Assembly/UnifiedEndpointBudget.lean)
- **Semiprime partners.** Lean proves the rough rank bounds, the factorization of a squarefree rank-two partner into distinct primes, the weighted layer partition, and the conditional rank-two lower bound. That implication uses input mass and distribution estimates. [Semiprime budget](lean/GoldbachChowla/Assembly/SemiprimeRoughBudget.lean)

## Research supplements

- **Complete low-product estimates.** The estimate for complete quotients applies to the original Vaughan rectangles and their actual dyadic prime family when the product modulus $pR$ is within the ordinary Bombieri–Vinogradov range. The source-sharpness lemma evaluates a supplied admissible rank-seven vector. The paper uses the prime number theorem to supply admissible rank-seven vectors for sufficiently large targets. High-product cancellation remains open. [Low-product interface](supplements/complete-low-product-20261207/README.md)
- **Finite Fourier, shape moments, and congruences.** The independent package checks cyclic Parseval, convolution energy, Liouville reweighting, finite exceptional-set counting, shape-moment rigidity and weak duality, and masked congruence cancellation and divisibility. It also proves the distinguished-window identity. Four exact certificate sets, of sizes 8, 12, 16, and 20, are replayed during Lean elaboration and independently in Python. Its verification records seven modules and 30 named theorem entries. The analytic and asymptotic extensions lie outside that package. [Package and build instructions](supplements/finite-methods-20261207/README.md) · [Audit record](supplements/finite-methods-20261207/audit/verification.json)
- **Square-root orientation.** The finite discrepancy theorem gives a common nonnegative weight with zero reflected convolution at a specified target and simultaneous control of a prescribed polynomial-size family of one-variable prime observations at square-root precision, with logarithmic factors. Lean also checks the reflected-pair energy bound and the separated-block zero-convolution identity. Infinite concentration and the analytic GRH transfer are outside the six-check replay. [Lean verification](supplements/grh-parity-obstruction-20261206/VERIFICATION.md)
- **Restricted compensation and dyadic energy.** Four owning modules prove the finite obstruction to compensating prime-source deletion by reducing the original composite loss, the bridge from the actual source to two short prime divisors, signed-compensation constraints, and a conditional dyadic energy criterion with eight exact moment-length inequalities. The uniform fine-scale energy input and local Y-window estimate remain open. [Restricted compensation](supplements/restricted-parity-20261206/README.md) · [Audit record](supplements/restricted-parity-20261206/verification/verification.json)
- **Remainder closure.** The exact actual-source split is $\mathcal C_H=R+\operatorname{Paid}_6$. With the six specified cost bounds totaling the limsup coefficient $0.12517027256355787\ldots$, the formal mass coefficient $0.23650126254228$ makes $R\le 0.1113P_J(N)/\log N$ sufficient. The stronger analytic mass input $0.2411562777535514\ldots$ makes $R\le 0.1159P_J(N)/\log N$ sufficient in its corresponding terminal. The six analytic prices and the remainder bounds enter as premises where stated. The separate audit covers 13 owning modules and 344 owned declarations. [Technical overview](RESEARCH_README_20261205.md) · [Remainder closure](supplements/remainder-closure-20261205/README.md) · [Audit record](supplements/remainder-closure-20261205/verification/verification.json)
- **Actual Type II estimates.** The one-root sieve supplies the support count on the specified fixed-positive-power integer rectangles. Lean proves a signed single-box main-scale bound and the complete canonical low-product estimate with its dyadic aggregation. The small global signed constant is still required. The separate audit covers 23 owning modules and 432 owned declarations. [Type II bridge](supplements/typeii-defects-20261205/README.md) · [Audit record](supplements/typeii-defects-20261205/verification/verification.json)
- **Fractional prime marking, 2026-12-04.** Continuous fractional marking and the optimized Selberg sieve yield a local cost for the specified three-prime by three-prime family. Lean checks an exact 4,096-cell integral certificate with coefficient $199791586544453/2000000000000000$ plus any fixed positive error. The fixed coefficient $0.0998957933$ gives a separate eventual bound at scale $P_J(N)/\log N$. The separate verification covers 64 modules. [Fractional marking](supplements/fractional-marking-20261204/README.md) · [Verification record](supplements/fractional-marking-20261204/verification/verification.json)

## Build and verification

Use **Lean 4.35.0**, Git, and the dependencies in the Lake manifest, including Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the `lean/` directory run the standard library build. [Lake manifest](lean/lake-manifest.json)

~~~sh
lake exe cache get
lake build GoldbachChowla
~~~

The historical baseline audit covers **430 Lean source modules, 47,566 owned declarations, and 46,047 public theorems**. It checks the elaborated environment, including private and generated declarations, full types, source freshness, dependency pins, and transitive axiom dependencies. The baseline and later replays report only `propext`, `Classical.choice`, and `Quot.sound`. [Release verification](RELEASE_VERIFICATION.md) · [Audit method](lean/docs/AuditMethod.md)

The baseline verification commands require Python 3.9 or later. The dated reports in the repository record the historical snapshot. Running these scripts generates reports for the checkout you use. The build accepts `--lean-bin` and `--lake-bin` for an external runtime. The audit accepts `--bin` pointing to its executable directory. [Official build script](lean/scripts/official_build.py) · [Declaration audit script](lean/scripts/audit.py) · [README check](lean/scripts/check_readme.py)

~~~sh
python scripts/official_build.py
python scripts/audit.py --build-report audit/official_lake_build.json
python scripts/check_readme.py
~~~

A later isolated replay rebuilt 20 extension modules and five audit entries, passing 95 named axiom checks. The low-product replay passed 18 named checks. To rerun these after building `GoldbachChowla`, use separate empty build directories and run the following from the repository root. [Extension guide](lean/docs/ReflectedExtensions.md) · [Replay script](lean/scripts/verify_research_extensions.py)

~~~sh
python lean/scripts/verify_research_extensions.py --scope core --build-dir /path/to/empty-core-directory
python lean/scripts/verify_research_extensions.py --scope low-product --build-dir /path/to/empty-low-product-directory
~~~

The semiprime and unified endpoint modules have separate audit entries with six and seven checks. Run them from the `lean/` directory after building the library. For the standalone finite-methods package, follow its own Lake build and certificate replay commands. [Semiprime checks](lean/audit/SemiprimeRoughBudgetChecks.lean) · [Endpoint checks](lean/audit/UnifiedEndpointBudgetChecks.lean) · [Finite-methods build](supplements/finite-methods-20261207/README.md)

~~~sh
lake env lean audit/SemiprimeRoughBudgetChecks.lean
lake env lean audit/UnifiedEndpointBudgetChecks.lean
~~~

## Manuscript correspondence and credits

The baseline correspondence maps 55 logical labels and 11 numbered results from the reviewed manuscript to Lean. It records the fixed shell, the arbitrary inverse-logarithmic precision, the actual finite-prefix centers, the discrete triangular tail, and the direct certified mass lower bound. The original TeX manuscript stays local. [Baseline alignment](lean/docs/FULL_MANUSCRIPT_ALIGNMENT.md)

GPT and Claude carried out a substantial part of the mathematical derivations. The Lean build and axiom checks are recorded separately above.

The vendored Bombieri–Vinogradov and prime Mertens proofs retain their Apache 2.0 notices. Mathlib and its dependencies retain their respective licenses. The release manifest records the SHA-256 hashes of the distributed files. [Third-party notices](THIRD_PARTY_NOTICES.md) · [File manifest](FILES_SHA256.json)
