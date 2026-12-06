# Goldbach at square-root precision

**Date:** 2026-12-06 (Asia/Shanghai)

This supplement constructs a common nonnegative weight for both sides of the Goldbach equation. The weight matches prescribed one-variable observations of the prime weight to square-root precision and has zero convolution at a prescribed even target. A block construction gives one weight with infinitely many isolated zero targets. Dirichlet GRH is an assumption for transferring classical marginal estimates and the exceptional-set bound.

## Conclusions

- **Single target.** Given \(N=2m\), a nonnegative base weight \(b\), and \(M\ge1\) prescribed bounded real observations, the same weight \(w\in\{0,2b\}\) is used at the two endpoints. Its convolution is zero at \(N\). Each observation has error less than \(\sqrt{2V\log(4M)}+b(m)\) when \(V>0\) bounds twice the base weight's squared mass.
- **Prime specialization.** For \(b=\mathbf1_{\mathbb P}\log\) and \(M\le N^K\), the error is \(O_K(\sqrt N\log N)\). All residue classes with \(d\le N^{1/2}\) give \(O(N)\) tests for one interval and \(O(N^3)\) with every integer-endpoint interval. One may include the real and imaginary parts of all character sums in the same family.
- **Common global weight.** The block construction keeps one-variable estimates across blocks. Under GRH it has at most \(O_\varepsilon(N^{1/2+\varepsilon})\) severe deficits in the stated \(N^{3/4}\)-length windows around its zeros. The usual exceptional-set bound and the observed marginals therefore allow isolated zeros in this model class.
- **Screening.** The revised N7 specifies the observation family and common-weight envelope. N8 tests common-level invariance. N9 applies parity tests to upper bounds, with the doubled-class model's admissibility checked separately. The orientation model does not assert that either separate bound in candidate 14 is false for the true arithmetic source.

See the [research paper](PAPER.md) for proofs, the literature comparison and revised screening rules.

## Lean verification

[GRHParity.lean](lean/GRHParity.lean) proves the finite exponential-potential inequality, simultaneous discrepancy, the exact reflection identity, and simultaneous zero convolution for the common block weight. It also checks the exact parity-ledger margin and the doubled-model upper-bound test. The paper supplies the infinite discrepancy estimate, neighboring-target stability and the analytic GRH transfer.

From the repository checkout, use the Lean and Mathlib versions pinned by the main project.

    cd lean
    lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Series Mathlib.Tactic
    lake env lean ../supplements/grh-parity-obstruction-20261206/lean/GRHParity.lean

The file ends with axiom reports for its main results. The [verification record](VERIFICATION.md) identifies the checked source and toolchain. The main project's baseline audit and this supplement's verification have separate scopes.
