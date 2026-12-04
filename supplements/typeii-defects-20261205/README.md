# Finite Type II identities, weighted projection and actual-source interfaces

Date: **2026-12-05** (Asia/Shanghai).

This supplement records the finite formal part of the recent Type II research. It imports the existing arithmetic source and uses the same pinned Lean 4.35.0 / Mathlib environment as the published reduction. It does not establish the complete reflected-core budget.

**Verification passed:** all nine modules were rebuilt in a fresh isolated directory. Lean audited all 160 owned declarations, including 127 theorems; no private declarations were present. Only `propext`, `Classical.choice` and `Quot.sound` occur in their axiom dependencies. The pinned base passed native Lake freshness, its 430 owned source files matched the published source bytes, and all guarded sources and artifacts of the 6063 external imported modules remained unchanged.

The final verification inventory, full types and declaration audit are recorded in [verification.json](verification/verification.json); the [source manifest](verification/source_manifest.json) binds the checked source bytes. The [formal scope audit](verification/FORMAL_SCOPE_AUDIT.md) states which analytic applications remain outside the finite formalization.

## The unchanged Goldbach condition

The baseline theorem remains the public mathematical terminal:

\[
\mathcal C_H(N)\le\mathcal B_J(N)/5
\quad\text{eventually for even }N
\quad\Longrightarrow\quad
R_{\mathbb P,J}(N)\ge\mathfrak S(N)|J_N|/30>0
\quad\text{eventually for even }N.
\]

Here \(R_{\mathbb P,J}\) is the ordered logarithmically weighted `primePairMass`, not the unweighted representation count. The cutoff is chosen sufficiently large and then fixed before the limit. The imported theorem is `GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget`. A complete all-even-integer Goldbach conclusion also requires the corresponding finite initial range. No new proof of the open complete-core inequality is claimed here.

## Source and coefficient interface

The finite kernel is built from the existing `GoldbachChowla.actualSource`, rather than an independently specified model:

\[
b_V(v)=\sum_{\substack{e\mid v\\e>V}}\Lambda(e),\qquad
a_{p,d,v}=\frac{b_V(v)}{\log(dv)}F_N(N-pdv).
\]

`ArithmeticKernel.lean` defines these arithmetic objects and proves
\(0\le b_V(v)\le\log v\), actual shell/unit/range support, and the source-height bound through the existing source theorems. Natural-number subtraction is guarded by the actual source: a nonzero entry implies `p*d*v < N`. `ActualTypeII.lean` also exports rough-support inheritance for the actual finite support.

`ActualTypeII.lean` includes the actual outer factors:

\[
S_p=\sum_{d,v}\mu(d)a_{p,d,v},\qquad
T=\frac1{\log N}\sum_p\log p\,S_p.
\]

The finite sets specify the intended integer boxes and cutoffs. No primality, squarefreeness or pairwise-coprimality conditions are added to the intermediate Vaughan variables. A finite decomposition into a model and a residual is proved as an equality; no cancellation estimate for an arbitrary residual is assumed.

## The coefficient after removing a low-product strip

Writing \(v=ew\), the low-product cutoff is on \(de\), rather than on \(dv\). Its exact complement is

\[
b_{\mathrm{high}}(d,v)
=\sum_{\substack{e\mid v\\e>V,\ de>R}}\Lambda(e),\qquad
b_{\mathrm{low}}(d,v)+b_{\mathrm{high}}(d,v)=b_V(v).
\]

`HighProductKernel.lean` proves this finite split, nonnegativity, coefficient domination, and the corresponding exact decomposition of the actual signed inner and outer sums. Each high raw entry has absolute value at most its original raw entry, and its support is contained in the original actual support. This domination is entrywise; the signed sums retain the exact low/high decomposition.

In general, the high coefficient depends on both \(d,v\). The theorem with hypothesis \(R<dV\) recovers the independent column coefficient \(b_V(v)\), because the cutoff is then vacuous. The original column-weight model may be used on complete original boxes or boxes entirely untouched by the strip. This finite identity does not prove that the low term is analytically negligible, and the complete rough-divisor identity below must not be transferred to an arbitrary partially cut high term.

## Exact square defects

`FiniteDefects.lean` proves the ordered identity

\[
\sum_{i,j}(x_i a_j-x_j a_i)^2
=2\left[\left(\sum_i x_i^2\right)\left(\sum_i a_i^2\right)
-\left(\sum_i x_i a_i\right)^2\right].
\]

It also proves the support-restricted identity, the support-zero defect, and the unsquared one-sided square identity. `actualSignedTypeIIInner_support_identity` instantiates the Lagrange identity with the actual source and `muR`, retaining the support-inside square sum rather than discarding it.

The finite amplitude/support estimate is proved for this same actual signed sum. In particular, the theorem

```lean
actualSignedTypeIIBox_main_scale_of_support_count
```

derives a finite main-scale bound from explicitly provided support-cardinality and outer-prime estimates. Its support-count hypothesis is an actual argument in the theorem type. The compiler does not prove that hypothesis merely because the implication compiles.

The research argument supplies a single-box `O(N / log N)` estimate using a one-root integer sieve. Its complete uniform asymptotic support-count bridge is **not yet formalized by this supplement**. The earlier `N / sqrt(log N)` Frobenius bound was a weaker intermediate estimate; recovering the main scale does not establish a sufficiently small global budget constant.

## The model uses both the source and the actual divisor weight

For a finite product cell, use

\[
w_{dv}=\frac{b_V(v)^2}{\log^2(dv)},\qquad
m_C=\frac{\sum_{(d,v)\in C}w_{dv}F_N(N-pdv)}
{\sum_{(d,v)\in C}w_{dv}}.
\]

The mean is defined as zero at zero total weight. `WeightedProjection.lean` proves centering, exact Pythagoras, minimum weighted squared error, the exact decrease relative to any old center, and the amplitude bound, including zero-weight cells. On a partially cut high-product box, the sampling weight must instead use the actual two-variable high coefficient; the column-weight analytic application is not asserted for that box.

`actualWeightedCellCenter_minimizes` and the companion actual-source theorems instantiate these results with the true `b_V` and `actualSource`. This minimizes a specified finite weighted energy. It does not claim monotonicity of the actual signed correlation or a new logarithmic reduction of its analytic error.

## Complete rough-quotient coefficients

`RoughCoefficient.lean` defines the complete finite divisor coefficient, retaining both Vaughan guards:

\[
C_{U,V}(q)=\sum_{\substack{d\mid q\\d>U,\ q/d>V}}
\mu(d)b_V(q/d).
\]

For \(q>1\), \(U,V\ge1\), and every prime factor of \(q\) greater than \(\max(U,V)\), Lean proves

\[
C_{U,V}(q)=\Lambda(q)-\log q.
\]

The prime, distinct-prime semiprime, and non-prime-power corollaries are included. The normalized non-prime-power coefficient is `-1`, and the fully aggregated actual-source contribution is exactly the negative actual source. This is an identity, not a new reflected-correlation bound. It must not be applied to an arbitrary selected dyadic sub-box.

## Product-variable identities

`ProductRelations.lean` formalizes the integer change of variables from the original pair of representations. It proves the affine parameterizations, shifted target identities, quotient recovery under nonzero-divisor hypotheses, the determinant identity

\[
u q'-(u-pr)q=Nr,
\]

and the two-parameter difference determinant \(-p^2\). It retains the distinction between a product variable and a true two-prime indicator. The algebra alone supplies no prime-distribution theorem.

## Files and proof coverage

| Module | Checked mathematical content |
| --- | --- |
| [FiniteDefects](lean/TypeIIDefects/FiniteDefects.lean) | Lagrange/variance identities, support defects, one-sided identities and finite support bounds |
| [WeightedProjection](lean/TypeIIDefects/WeightedProjection.lean) | Nonnegative weighted means, zero-mass case, Pythagoras, optimality and height |
| [ProductRelations](lean/TypeIIDefects/ProductRelations.lean) | Integer product substitutions and affine/determinant identities |
| [ArithmeticKernel](lean/TypeIIDefects/ArithmeticKernel.lean) | True truncated Mangoldt coefficient and old-source kernel/support/height |
| [RoughCoefficient](lean/TypeIIDefects/RoughCoefficient.lean) | Complete rough divisor aggregation and its actual-source identity |
| [ActualTypeII](lean/TypeIIDefects/ActualTypeII.lean) | Actual signed finite box, exact defect, weighted center and explicit support-count implication |
| [HighProductKernel](lean/TypeIIDefects/HighProductKernel.lean) | Exact low/high divisor cutoff, actual signed decomposition, domination and support containment |
| [FiniteDefectsAudit](lean/TypeIIDefects/FiniteDefectsAudit.lean) | Additional theorem/axiom probes |
| [All](lean/TypeIIDefects/All.lean) | Aggregate imports and checks against the unchanged conditional Goldbach terminal |

No new global analytic axiom is declared. New analytic premises, where present, are visible function arguments. The allowed logical axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

First build the pinned baseline `lean/` project as described in the repository README. Then run, from the repository root:

```sh
python supplements/typeii-defects-20261205/lean/verify_typeii.py --base lean
```

If the pinned compiler is not on `PATH`, pass `--lean-bin /path/to/lean`. A separately built base can be passed with `--base`; its mathematical source bytes must match the checked-in baseline. The verifier rebuilds the supplementary modules and audits their checked declarations, full types, standard-axiom dependencies and safety, while guarding the base and new source hashes. Build products remain outside the published source manifest.

## Remaining analytic obligations

The actual rectangular support count, the complete new Vaughan low-product application, and local-model analytic cancellation have paper derivations whose complete Lean bridges are still needed. The last application also needs the matching small-modulus Moebius progression/Siegel-Walfisz interface. The final signed numerical residual budget remains unproved. The weighted projection and finite defect identities do not supply those estimates by themselves. The open research target `0.0733998821` is not proved by this supplement.

The [current research README](../../RESEARCH_README_20261205.md) describes the broader route. Mathematical development and Lean verification are reported separately.
