# Formal scope audit: actual Type II bridges

Date: 2026-12-05.

The [current verification](verification.json) freshly rebuilt 23 TypeIIDefects modules and 11 required Fractional source dependencies. All 432 TypeII-owned declarations, including 368 theorems, were audited with full types and transitive axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The original baseline and historical finite release retain their separate verification scopes.

## Actual support counting is now a theorem

The earlier finite theorem `actualSignedTypeIIBox_main_scale_of_support_count` deliberately accepted a support-cardinality estimate. The new theorem `actualTypeIISupport_uniform_card` supplies it on actual integer rectangles:

```text
fixed epsilon>0, gamma=min(epsilon,1/32),
for all sufficiently large N, uniformly in prime p, V, M>=1 and H,
epsilon*log N <= log H ->
card(actualTypeIISupport in Ico M (2M) x Ico H (2H))
  <= (32*exp(1)/gamma+1024)*M*H/log N.
```

There is no row-count, sieve-remainder or new distribution premise in that theorem. It is not a theorem for arbitrary sparse sets or for rows of arbitrary short length. Its eventual target threshold precedes all varying arithmetic parameters. It holds for sufficiently large targets individually, not just on average over targets.

The source is the existing `actualSource`, rather than a density model. Its nonzero values retain shell, unit and roughness conditions. The integer affine sieve uses `natAbs(N-A*v)` only in the generic counting stage; the nonzero actual source proves `A*v<=N`, so this agrees with the original natural subtraction where used.

The sieve product omits primes dividing `A`. All other selected primes give one residue class, and the literal interval-count error is proved at most one. If `(A,N)>1`, the actual row is empty. The same optimizing weights and actual denominator are used through the finite bound and its analytic application.

The denominator is explicitly the squarefree, coprime sum of `1/phi(d)`. Its lower bound follows from the harmonic comparison and finite weighted gcd injection, not from an assumed Euler-product asymptotic. The factor `A/phi(A)` is retained. The already proved mean-totient estimate supplies its rectangle average. The logarithmic sieve schedule is verified below the original source roughness scale and its explicit error is absorbed uniformly.

## Original signed single boxes

`actualSignedTypeIIBox_uniform_main_scale` combines that actual support count, the actual raw amplitude and the elementary outer-prime bound. On the stated positive-power boxes it proves

```text
|T_box| <= 6*(32*exp(1)/gamma+1024)*actualSourceHeight*P*M*H/log N.
```

Thus the previous single-box `O(N/log N)` paper estimate has a Lean terminal when `PMH=O(N)`. The numerical constant is coarse. This does not give the required small one-sided constant or a complete-core budget.

## Preserve the order before centering

Every support statement in this chain concerns the original `F_N`. Subtracting a model can introduce nonzero residual entries. `ResidualTransfer.lean` therefore proves the exact outer identity first and transfers the original-sum estimate only with a separate model-sum bound. It contains no residual support theorem.

Weighted projection proves finite energy optimality, including zero-weight cells. It does not by itself prove a logarithmic saving of the actual signed mixed correlation. The model's analytic cancellation requires its own proof.

## Low/high coefficient and complete low-product payout

The exact low/high coefficient cutoff remains on `d*e`, where `e|v` and `e>V`. The high coefficient depends on both `d,v` unless the cutoff is vacuous on the whole box. Entrywise domination is not interpreted as domination of a signed sum.

The new low-product chain has the following actual-source terminals:

- complete finite divisor regrouping `r=d*e`, retaining the actual Moebius/Mangoldt coefficients and all strict guards;
- canonical original integer rectangle equals the complete quotient sum, then its literal finite source center plus actual progression defect; the center numerator is the original source over `n<=N-2p`, not a unit-`q` sample mean;
- non-unit progression samples are proved zero, and the genuine reciprocal-log weight is handled by finite Abel summation;
- arbitrary logarithmic precision for the complete aggregate actual-source BV defect at the old BV modulus boundary;
- the exact shared-prime totient correction and genuine four-prefix GY identity, including the `1/ell` term;
- uniform large-prime short-prefix control and arbitrary logarithmic precision for the complete arithmetic coefficient `K`;
- an actual coarse bound for the unmodified finite center numerator, followed by harmonic and reciprocal-square outer-prime bounds;
- `actualLowCompleteQuotientBox_log_precision` for the complete canonical low-product sum, and `actualLowCompleteQuotientDyadic_log_precision` for its selected dyadic family.

The last two statements have no desired-smallness, center-smallness or support-count premise. Their remaining premises are deterministic range conditions: fixed `delta,eta>0`, `N^delta<=U`, `V>=1`, `1<=R<=N`, prime `p>=N^eta`, `p<=N`, `p*R<=Q` below `sqrt(N)/log^b N`, and `2p<N`. The requested precision fixes `b` before `N` and all moving cutoffs. The family theorem proves its logarithmic index count using `Nat.log 2 N`; it does not assume a bound for the family sum.

Extending the finite center numerator to all `n<=N` has its own proved identity under `2p <= (1-s.right)*N`. The payout uses the exact truncated center and does not require or silently assume that extra extension.

This payout is for complete canonical quotient/original rectangles. It is not asserted for arbitrary partial dyadic masks or for the high-product kernel. The old Type I payment is unchanged, and a negligible low strip is not counted again as independent negative credit.

The canonical rectangle has literal bounds `d in Icc (U+1) (N/p)` and `v in Icc 1 (N/p)`. The dyadic-family theorem controls selected indices and all displayed per-block ranges. It does not itself define the paper's particular floor schedule or require `ps_i` to be `[2^i,2^(i+1))` primes; those definitions and their deterministic range checks belong to a concrete application.

## What is still outside this verification

The complete signed reflected-core budget and the working `0.0733998821` target remain unproved. An `O(N/log N)` main-scale estimate with the above coarse constant does not supply that budget.

The optional small-modulus Moebius progression/Siegel-Walfisz interface for analytic local-model cancellation remains separate. The original support estimate cannot bypass it by claiming the residual is sparse.

New local paper results about nonnegative-source BV and prices such as the improved three-prime costs use a different sieve density, `1/(ell-1)`, with a denominator containing `1/(ell-2)`. They are not certified by the integer-row `1/ell` sieve in this supplement. Their own source-family BV, uniform denominator and numerical application need distinct Lean statements.

No unconditional binary Goldbach theorem, effective cutoff or finite initial-range verification is claimed. The imported eventual conditional Goldbach terminal is unchanged.

## Reproducibility and historical evidence

The verifier rebuilds the actual required Fractional dependency closure together with the TypeII sources in one new output directory. It does not load either supplement's development cache. It verifies baseline source identity, native Lake freshness, dependency pins/cleanliness, selected source hashes and imported artifacts before and after, then audits every TypeII-owned checked declaration.

The earlier nine-module verification belongs to source commit `23973ddc4dcc665535abce96b3c2539afe4231be`. Its run record is retained as historical evidence; the canonical current `verification.json` and `source_manifest.json` refer to this expanded source snapshot.
