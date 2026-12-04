# Formal scope audit: finite Type II defects

Audit date: 2026-12-05.

The independent final [verification record](verification.json) passed: all 9
supplementary modules were freshly rebuilt, and all 160 owned declarations
(including 127 theorems, with no private declarations present) were audited.
Only the three standard permitted axioms occurred. This engineering result is
subject to the mathematical scope distinctions below.

## Finding

The supplement verifies finite real identities, finite weighted projections, and
explicit arithmetic entries built from the existing `actualSource`. These are
substantive kernel-checked statements. They do **not** currently constitute an
unconditional Lean proof of the analytic single-box bound `O(N / log N)`, the new
Vaughan low-product-strip estimate, or the final numerical remainder budget.

In particular, a theorem accepting a support-cardinality bound as an explicit
argument is a proved **conditional implication**. A successful compilation and a
`#print axioms` output containing only Lean's standard axioms do not supply that
argument.

This audit inspected the baseline Lean source, the existing Fractional supplement,
and the new finite modules. It did not rebuild the whole baseline or certify a new
analytic estimate by testing finitely many integers.

## What is already connected to the actual source

The baseline has literal arithmetic source theorems, rather than an abstract
replacement density:

- `GoldbachChowla.actualSource_nonzero_rough` in
  `lean/GoldbachChowla/Source/SmallFactorCancellation.lean` proves
  `actualSource s N n ≠ 0 → AllPrimeFactorsRough n`.
- `AllPrimeFactorsRough n`, defined in `Source/RoughSupport.lean`, means
  `∀ ell, ell.Prime → ell ∣ n → n ≤ ell^16`.
- `actualSource_abs_le_uniform` and
  `actualSource_abs_le_uniform_log_target` prove the actual height bound with
  `H_g = (16 / 5) * 2^16`, retaining the original source and unit projection.
- The new `ArithmeticKernel.lean` defines `truncatedMangoldt` as the actual
  truncated von Mangoldt divisor sum and proves its nonnegativity and upper bound
  by `log v`. It defines `rawTypeIIEntry` using the existing `actualSource` and the
  exact factor `truncatedMangoldt V v / log (d * v)`.
- `rawTypeIIEntry_nonzero_support`, its range/product consequences, and the
  uniform entry-height bound retain the actual shell and source unit condition.
- `actualTypeIISupport` is the actual finite nonzero-entry filter inside a product
  of two finite sets. The finite bound
  `rawTypeIIBoxSum_abs_le_of_support_card` takes a cardinality majorant as an
  **explicit hypothesis**.

The raw entry does not by itself include the outer `muR d` or prime-
`log p / log N` assembly. `ActualTypeII.lean` supplies those factors explicitly in
`actualSignedTypeIIInner` and `actualSignedTypeIIBox`. Its exact support identity,
finite support bound, and `actualSignedTypeIIBox_main_scale_of_support_count`
therefore apply to the signed finite expression. The last theorem retains both
the support-cardinality estimate and the outer prime-sum estimate as explicit
hypotheses. No unweighted entry sum is identified with the signed expression.

The same module proves an exact finite model/residual decomposition and
instantiates the weighted projection with the genuine
`truncatedMangoldt V v / log (d*v)` sampling coefficient. Zero-weight cells are
covered by the general weighted-mean theorems. No analytic residual-cancellation
bound is inferred from this decomposition or its least-squares optimality.

`HighProductKernel.lean` supplies the exact low/high cutoff on `d*e`, where
`e` is a divisor of `v` in the genuine truncated Mangoldt sum. The resulting
high coefficient generally depends on both `d` and `v`. The module proves
nonnegativity, low+high equality, domination by the original raw kernel,
support containment, and exact signed inner/outer decompositions. Under the
explicit vacuity condition `R < d*V` it recovers the original column coefficient.
It does not transfer the column-weight model cancellation or the complete
rough-divisor identity to a partially cut high-product box.

`FiniteDefects.lean` proves the ordered Lagrange identity, support-restricted
Lagrange/Cauchy identities, the exact support-zero deficit, the unsquared Young
identity, and support-sensitive absolute-value bounds. The first factor of the
support-restricted Lagrange identity is unrestricted outside the genuine support
of the second factor. `FiniteDefectsAudit.lean` was run successfully: its fourteen
probes depend only on `propext`, `Classical.choice`, and `Quot.sound`.

`WeightedProjection.lean` supplies finite nonnegative-weight means, centering,
Pythagoras, least-squares optimality, energy decrease, and the height bound. These
are finite algebraic facts. They do not assert a logarithmic reduction of the
actual weighted residual energy or an analytic small-modulus Type II estimate.

## The precise cardinality interface still needed

To turn the paper single-box argument into an unconditional Lean theorem, one
needs a result for the actual reflected rectangular support, schematically

```text
card { (d,v) in [M,2M) x [H,2H) :
       rawTypeIIEntry s N p V d v != 0 }
  <= C * M * H / log N,
```

with all casts, sufficiently-large-target quantifiers, dyadic endpoints, and the
fixed-positive-power hypotheses on `M,H` made explicit. It is not a claim for
arbitrary sparse finite sets in place of those integer intervals.

The paper proof reduces this to a **one-root** rough-value count for
`N - p * d * v`, followed by averaging `kappa(d) = d / phi(d)`. No directly callable
theorem closing this actual rectangular-support interface was found in the
inspected Lean modules.

One useful part of that averaging step already exists:

```lean
GoldbachChowla.paper_sum_totient_ratio_le_exp_one (H : Nat)
```

in `Analytic/TotientSummatory.lean`, with conclusion

```text
sum_{1 <= n <= H} n / phi(n) <= exp(1) * H.
```

Thus the required mean-totient-ratio estimate is not being listed as a missing
baseline ingredient. The unimplemented bridge is principally the uniform actual
one-root row sieve and its assembly into the rectangular support bound, including
the coefficient-degenerate local branches and the sieve error/level schedule.

Pointwise roughness alone is not a cardinality estimate. The baseline elementary
`progression_subset_card_le` in `Analytic/ActualPrefixEnvelope.lean` bounds a
progression by `N / q + 1`; it has no roughness-generated `1 / log N` factor.

## Why the existing finite sieves are not a direct closing theorem

The inspected Fractional files are under
`supplements/fractional-marking-20261204/lean/Fractional/` in this repository, with
the corresponding local source in the public 20261204 supplement.

1. `IndexedSieve.optimized_indexed_upper` is a genuine generic finite upper sieve.
   Its right-hand side still contains the literal divisibility remainders and a
   denominator. Instantiating the data and proving the actual remainder and
   denominator bounds are mathematical obligations; the generic theorem does not
   erase them.

2. `AffineSieveApplication.affine_interval_sieve_upper` proves an actual
   **two-root** affine-product bound. Its hypotheses require both affine
   coefficients to be nonzero modulo every sieve prime. A Vaughan variable `d`
   is a general integer, and primes dividing `p*d` create a zero-root branch for
   the single linear source value when the constant is a unit. This is not the
   existing two-root setup. A new one-root sieve can omit those primes and retain
   their totient correction, but that construction and its uniform bound are not
   an already supplied instantiation.

3. `ActualSieveFiber.actualFiberCount_sieve_upper` applies to the separately
   defined `badPair` fibers: both sides are restricted rough triples, with genuine
   marked prime factors `p,u`. Its rough cutoff has exponent `8/25` and its proof
   derives primeness/admissibility of both marked coefficients. The present Type
   II source is the full signed `F_N`, whereas its intermediate partner factors
   are unrestricted Vaughan integers. Requiring the partner or its factors to
   be rough primes would change the sum. An upper bound for the intersection of
   two rough conditions does not upper-bound the larger one-root support.

4. `AffineAnalyticSieve.affine_interval_sieve_uniform` makes that same two-root
   estimate analytic, but retains its affine-equation and coefficient-
   nonvanishing hypotheses. It is not an unconditional theorem about the new
   `actualTypeIISupport`.

These are reusable foundations, not evidence that no suitable one-root bridge can
be formalized. The audit finding is the absence of the required completed
interface in the inspected code, not a mathematical impossibility claim.

## Analytic statements that remain outside this finite formalization

The baseline separately proves `actualFullPrefixBV_unconditional` in
`Analytic/ActualSourcePrefixBV.lean` and `gyUniform_log_precision` /
`gyUniform_nat_log_precision` in `Analytic/GYUniform.lean`. Existing Vaughan
machinery is also available. Importing these inputs does not automatically prove
the new application described in the research notes.

The new low-product strip still needs a formal assembly of its finite divisor
aggregation, actual ordinary-BV center, the shared-prime `phi(p*r)` correction,
all four GY prefixes with auxiliary target `N*ell`, the outer multiplicities,
moving endpoints, and the precision-dependent `B(A)` quantifiers. The finite
defect modules do not establish that analytic payout theorem.

Likewise, the local-model small-modulus cancellation, the paper rough-support
rectangle estimate, and their sufficiently-large-target schedules are not proved
merely by the new finite weighted-projection identities. Their analytic proofs
must be connected explicitly before those conclusions are labeled
kernel-verified.

Additional local and literature lookup confirmed that the actual whole-source
BV, center conversion, GY and mean-totient estimates already have Lean proofs.
The new low-strip and complete-box model applications have paper derivations;
their full Lean wrappers have not been supplied here. The small-modulus Moebius
progression/Siegel-Walfisz input for the model application also needs an exact
formal interface. Generic Selberg upper-sieve results provide a route to the
support count, while the bilinear condition in the
[Friedlander-Iwaniec asymptotic sieve](https://arxiv.org/pdf/math/9811186)
is an additional hypothesis, rather than a proved estimate for this actual
mixed source. No matching completed proof of the final signed numerical
residual was found in the inspected materials.

The present publication may therefore accurately claim:

- checked finite identities and finite least-squares optimality;
- checked use of the actual source in the arithmetic entry, support, and height;
- checked finite consequences **conditional on explicitly provided analytic
  support or error bounds**;
- separate research derivations of the new analytic estimates, pending the
  missing formal bridges.

It must not infer the final `0.0733998821` budget or an unconditional Goldbach
conclusion from these finite modules.
