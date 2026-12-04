# Actual Type II support and low-product bridges

Date: **2026-12-05** (Asia/Shanghai).

This supplement connects the earlier finite Type II identities to the actual arithmetic source. It proves an unconditional original-source support count on fixed-positive-power integer rectangles and the resulting signed single-box main-scale bound. It also supplies exact low-product regrouping, actual-source BV error transfer and GY control of the complete arithmetic center. The complete reflected-core numerical budget remains open.

Final verification: **23 TypeIIDefects modules**, all **432 owned declarations** including **368 theorems**, rebuilt and audited. The required **11 Fractional dependency modules** were also rebuilt from checked-in source in the same isolated output tree. Only `propext`, `Classical.choice` and `Quot.sound` occur in the audited axiom dependencies. See the [verification record](verification/verification.json), [source manifest](verification/source_manifest.json) and [scope audit](verification/FORMAL_SCOPE_AUDIT.md).

The earlier nine-module finite release is preserved at Git commit `23973ddc4dcc665535abce96b3c2539afe4231be`. Its historical audit remains separate from this expanded verification.

## The original Goldbach implication is unchanged

The baseline theorem `GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget` still proves, at the same sufficiently large fixed cutoff,

\[
\mathcal C_H(N)\le\mathcal B_J(N)/5
\quad\text{eventually for even }N
\quad\Longrightarrow\quad
R_{\mathbb P,J}(N)\ge\mathfrak S(N)|J_N|/30>0
\quad\text{eventually for even }N.
\]

Here the prime-pair mass is logarithmically weighted. A conclusion for every even integer at least four also needs the finite initial range. This supplement does not prove the complete-core hypothesis, an effective common threshold, or the working remainder target `0.0733998821`.

## The actual source and the exact coefficient

The kernel retains the existing `GoldbachChowla.actualSource`, the true Moebius coefficient and the actual truncated Mangoldt sum:

\[
b_V(v)=\sum_{\substack{e\mid v\\e>V}}\Lambda(e),\quad
a_{p,d,v}=\frac{b_V(v)}{\log(dv)}F_N(N-pdv),\quad
T=\frac1{\log N}\sum_p\log p\sum_{d,v}\mu(d)a_{p,d,v}.
\]

Lean proves `0 <= b_V(v) <= log v`, the inherited shell/unit/range/rough support and the uniform source height
\(H_g=(16/5)2^{16}\). Nonzero source entries guard natural-number subtraction. The intermediate Vaughan variables remain general integers.

The low/high cutoff is on `d*e`, where `e` is a divisor of `v`. The exact high coefficient

\[
b_{\rm high}(d,v)=\sum_{\substack{e\mid v\\e>V,\ de>R}}\Lambda(e)
\]

generally depends on both variables. Lean proves the exact low+high split of the coefficients and signed inner/outer sums, entrywise domination and support containment. Under `R < d*V`, the high coefficient equals the original column coefficient. The independent-column model is not transferred to a partially cut high-product box.

## The support-cardinality premise is now discharged

For fixed \(\varepsilon>0\), put

\[
\gamma=\min(\varepsilon,1/32),\qquad C_\varepsilon=32e/\gamma+1024.
\]

For each fixed shell, all sufficiently large \(N\), every prime \(p\), every \(V\), and all integer \(M,H\) with \(M\ge1\) and \(\varepsilon\log N\le\log H\), Lean proves

\[
\#\{(d,v)\in[M,2M)\times[H,2H):a_{p,d,v}\ne0\}
\le C_\varepsilon\frac{MH}{\log N}.
\]

The threshold is uniform in `p,V,M,H`. This is `actualTypeIISupport_uniform_card`; it has no sieve remainder or support-count hypothesis. It applies to all sufficiently large targets, and therefore to even targets.

The proof uses the actual one-root affine row sieve. Primes dividing the affine coefficient are omitted, and non-unit source rows are proved empty. Exact interval residue counts have error at most one. The same optimizing weights give, for `A>0` and `R>=1`,

\[
G_A(R)=\sum_{\substack{1\le d\le R\\d\ \mathrm{squarefree},\ (d,A)=1}}\frac1{\varphi(d)},
\qquad G_A(R)\ge\frac{\varphi(A)}{2A}\log R.
\]

The source's roughness excludes every sieve prime when `R^16 <= s.left*N`. A fixed-power schedule gives enough logarithmic depth and an error bounded by `1024*H/log^6 N`. The existing mean-totient theorem supplies
\(\sum_{M\le d<2M}\kappa(pd)\le4eM\), without an extra logarithmic loss.

On a dyadic prime block, `actualSignedTypeIIBox_uniform_main_scale` consequently proves

\[
|T_{P,M,H}|\le6C_\varepsilon H_g\frac{PMH}{\log N}.
\]

Thus `PMH <= K*N` gives a genuine single-box `O(N/log N)` theorem. The constants are coarse; this does not establish the small global signed budget or an estimate for arbitrary short rows.

## The original source is bounded before the residual

Lean retains the exact Lagrange square defect, support-zero defect and one-sided square identities. The actual `b_V^2/log^2(dv)` weighted cell mean minimizes the specified finite squared error, including zero-weight cells.

`ResidualTransfer.lean` proves the actual outer decomposition `T = model + residual`, and transfers an original-sum bound only after a separate model estimate. For example,

\[
T\le B,\quad |T_{\rm model}|\le E
\quad\Longrightarrow\quad T_{\rm residual}\le B+E.
\]

The residual can be dense. No original-source support-cardinality theorem is applied to `F_N-model`, and projection optimality alone supplies no analytic correlation saving.

## Actual low-product arithmetic and BV/GY bridges

`LowProductAggregation.lean` proves the complete finite regrouping `r=d*e`, retains both Vaughan guards and establishes `|beta(r)| <= log r`. `LowProductReflection.lean` identifies the canonical original integer rectangle with the complete quotient sum and then with its literal finite source center plus the actual progression discrepancy. The center numerator sums the unmodified source over `1 <= n <= N-2*p`, with the actual reciprocal-log weight, and is divided by `phi(p*r)`; it is not the unit-`q` sample mean. The numerator can be extended to all `n<=N` under the separate shell-separation condition `2*p <= (1-s.right)*N`. That extra extension is not needed for the payout theorem. Non-unit progression samples are proved zero; the center is never replaced by a density or set to zero.

The canonical original rectangle is `d in Icc (U+1) (N/p)` and `v in Icc 1 (N/p)`, with the genuine low-product coefficient and actual source. It is not an arbitrary selected dyadic sub-rectangle.

`LowProductBV.lean` applies finite Abel summation to the genuine reciprocal-log weight and proves arbitrary logarithmic precision for the aggregate BV error at the old modulus boundary. The bound retains the actual center, product multiplicities, cutoff endpoints and all outer logarithmic weights.

The shared outer-prime totient correction is exact. Prime-power prefixes retain the necessary `1/ell` correction and four genuine GY windows. `LowProductCenter.lean` proves, for every fixed `delta>0` and integer precision `A`, uniformly in `U,V,R` with `R<=N` and `N^delta<=U`,

\[
\left|\sum_{\substack{r\le R\\(r,N)=1}}\frac{\beta_{U,V}(r)}{\varphi(r)}\right|
\le\frac{C_{\delta,A}}{\log^A N}
\quad\text{eventually for even }N.
\]

The large-prime short-prefix correction is paid using its actual `1/ell` factor and the reciprocal-totient bound. There is no hypothesis asserting the desired center cancellation.

`LowProductPayout.lean` combines that proved center cancellation with the actual-source BV defect and exact reflection. For fixed `delta,eta>0` and any integer precision `A`, it proves `|T_low| <= C*N/log^A N` for the complete canonical quotient/original rectangle, uniformly under `V>=1`, `1<=R<=N`, `N^delta<=U`, prime `p` in `[N^eta,N]`, `p*R<=Q<=sqrt(N)/log^b N`, and `2p<N`. The precision fixes `b` before the target and moving cutoffs. `LowProductDyadic.lean` proves the corresponding payout after summing any selected feasible dyadic indices in `range (Nat.log 2 N + 1)`, including the logarithmic counting cost. There is no caller-supplied center or error smallness premise. The old Type I payment is unchanged; a negligible strip is not consumed again as independent negative credit.

The family theorem uses selected indices in `range (Nat.log 2 N + 1)` and verifies their counting cost. It does not define a particular paper's floor schedule or assert that `ps_i` is its dyadic prime interval. A concrete choice must still satisfy the displayed deterministic range conditions.

The support and payout terminals are in [ActualSupportAsymptotic.lean](lean/TypeIIDefects/ActualSupportAsymptotic.lean), [LowProductPayout.lean](lean/TypeIIDefects/LowProductPayout.lean) and [LowProductDyadic.lean](lean/TypeIIDefects/LowProductDyadic.lean). The exact source/model ordering is in [ResidualTransfer.lean](lean/TypeIIDefects/ResidualTransfer.lean).

The complete rough-quotient identity `Lambda(q)-log q` remains a separate full-divisor identity. It is not asserted for an arbitrary dyadic sub-box or a partially removed low/high strip.

## Verification and reproduction

Pinned versions are Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. First build the repository's baseline `lean/` project. Then run from the repository root:

```sh
python supplements/typeii-defects-20261205/lean/verify_typeii.py --base lean
```

Pass `--lean-bin /path/to/lean` if needed. An external built baseline is accepted only when its 430 owned Lean source files match the checked-in baseline byte for byte. The verifier freshly compiles the required Fractional source dependency closure, then the TypeII modules; it never loads either supplement's development build cache.

The verifier audits every TypeII-owned checked declaration, including generated/private declarations, prints full types, checks transitive axioms and direct kernel safety, and guards selected sources and imported artifacts before and after. The baseline audit and the earlier 64-module Fractional audit retain their separate scopes.

## Remaining mathematical scope

The optional local-model analytic cancellation still needs its exact small-modulus Moebius progression/Siegel-Walfisz interface. The final mixed signed residual and its explicit global numerical budget remain unproved. The new upper-bound prices derived in separate paper notes from nonnegative-source BV and a sieve density `1/(ell-1)` are not certified by this integer-row sieve, whose local density is `1/ell`.

GPT and Claude contributed substantially to the mathematical development. Formal verification and outstanding arithmetic obligations are recorded separately.
