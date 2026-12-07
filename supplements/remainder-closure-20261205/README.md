# Actual-remainder closure and current Goldbach route

Date: **2026-12-05** (Asia/Shanghai).

This supplement makes the implication from an estimate for the **actual arithmetic remainder** to eventual Goldbach explicit. It keeps the original signed source, unit projection, interior shell and fixed hard cutoff. It does **not** prove the outstanding remainder estimate or an unconditional binary Goldbach theorem.

The [paper-results note](PAPER_RESULTS.md) records the numerical inputs, the complete-fiber method and the later five- and six-prime partner estimates. Its analytic prices are distinguished from the conditional Lean assembly.

The self-contained English paper notes give the [six-payment estimates](paper/SIX_PAYMENT_ESTIMATES.md), [stronger actual source mass](paper/SHARP_SOURCE_MASS.md), [whole six-prime endpoint argument](paper/F6_COMPLETE_SMALL_PRIMES.md) and [coverage with remaining gaps](paper/R_COVERAGE_AND_GAPS.md). The stronger source-mass note supplies a paper proof for the `.241156...` input; it does not upgrade that input to an unconditional Lean mass terminal.

## The fixed objects

Fix an admissible proportional shell $J_N=(\alpha N,\beta N]$, with $0<\alpha<\beta<1$ and $\beta\le2\alpha$. Write

$$
L=\log N,\qquad P_J(N)=\mathfrak S(N)|J_N|.
$$

Use the repository's original `actualSource`, including its $N$-unit condition and retained composite terms. Choose the cutoff exponent once, sufficiently large, and use that same cutoff in the arithmetic kernel, finite center, paid terms and remainder. All eventual assertions concern **every sufficiently large even $N$**.

Let $\mathcal C_H$ be the complete centered core. The six actual payments in this route are

$$
\operatorname{Paid}_6
=D_{3,.32}+D_{4,.22}+Q_5+Q_6+Q_{2,\mathrm{small}}+Q_{2,\mathrm{edge}},
\qquad
R=\mathcal C_H-\operatorname{Paid}_6.
$$

Thus $\mathcal C_H=R+\operatorname{Paid}_6$ is an identity of finite arithmetic quantities. **$R$ is not defined by subtracting six numerical upper bounds.** The finite center is retained once in $R$.

The finite bridge reindexes the actual core using its strict head-divisor kernel ($d<K$). Its exact relation to the complementary tail kernel ($K\le d$) is `head = tail - primeWeight`; they agree on composite partners. Every displayed payment family has composite partner rank, so this identification is exact there. The full-domain bridge retains the prime correction and the single finite center.

For $D_3,D_4$, only the composite-source positive cost is removed; the corresponding prime-source negative credit remains in $R$. Each $Q$ is the full signed contribution on its specified partner family, including its internal composite-source credit. That credit cannot be used a second time.

## The conditional closure

The ordinary source-mass, tail and finite-center results give, with arbitrary fixed positive precision,

$$
\frac{R_{\mathbb P,J}(N)}{P_J(N)}
\ge \frac{\sum_nF_N(n)}{|J_N|}
-\frac{L\,\operatorname{Paid}_6(N)}{P_J(N)}
-\frac{L\,R(N)}{P_J(N)}-o(1).
$$

Consequently, suppose the **same arithmetic objects** satisfy

$$
\liminf_{\substack{N\to\infty\\2\mid N}}
\frac{\sum_nF_N(n)}{|J_N|}\ge c,
\qquad
\limsup_{\substack{N\to\infty\\2\mid N}}
\frac{L\,\operatorname{Paid}_6(N)}{P_J(N)}\le a.
$$

For any fixed $r<c-a$, an eventual one-sided estimate

$$
\boxed{R(N)\le r\,P_J(N)/L}
$$

then implies $R_{\mathbb P,J}(N)>0$ for every sufficiently large even $N$. The implemented native terminal gives the explicit lower bound $(c-a-r)P_J/2$. At the paper level, arbitrary fixed error precision also permits any fixed mass coefficient below $c-a-r$. The proof chooses all asymptotic errors smaller than a fixed part of this strict margin and takes a common threshold.

The Lean assembly formalizes this implication and its specialization to the actual six-payment remainder. The six analytic price estimates and the final upper bound for $R$ remain explicit inputs where they have not been independently formalized. Formalizing the implication does not discharge those inputs.

The new closure namespace is `GoldbachChowla.RemainderClosure`. Its main interfaces are:

| Module | Statement or responsibility |
| --- | --- |
| [NativeResidualClosure.lean](lean/RemainderClosure/NativeResidualClosure.lean) | `ActualMassLowerAt`, `ScaledUpperAt`, the literal `actualResidual`, and `goldbach_of_native_residual_upper`; ordinary analysis is supplied internally |
| [SharpenedMass.lean](lean/RemainderClosure/SharpenedMass.lean) | `actual_lean_mass_lower` for the actual arithmetic source, with coefficient `.23650126254228` |
| [ActualSixPayments.lean](lean/RemainderClosure/ActualSixPayments.lean) | Literal partner kernel and its full finite core/center bridge, six disjoint payment masks, actual signed payments, `actualSixRemainder` and the literal five-/six-prime regions |
| [BudgetConstants.lean](lean/RemainderClosure/BudgetConstants.lean) | Exact rational prices, strict margins and the conditional `.1113`, `.1159`, `.0498`, `.0544` wrappers |
| [SixPaymentClosure.lean](lean/RemainderClosure/SixPaymentClosure.lean) | The actual six-payment `.1113` / `.1159` terminals; literal five-/six-prime `.0498` / `.0544` terminals; and further three-prime-strip `.0233` / `.0279` terminals |

`ActualMassLowerAt` and `ScaledUpperAt` use arbitrary-positive-epsilon eventual inequalities, expressing the relevant liminf and limsup statements. The native theorem retains the mass input, paid upper bound, residual upper bound and strict margin as visible hypotheses. The sharpened-mass specialization supplies its mass input internally; the stronger paper-mass specialization deliberately retains that extra premise.

## Exact prices and two mass channels

The paper estimates supply these upper coefficients for normalized **limsup**, without separately rounding each price upward:

| Actual payment | Limsup coefficient |
| --- | ---: |
| $D_{3,.32}$ | $2207934023/62500000000$ |
| $D_{4,.22}$ | $7790937279/500000000000$ |
| $Q_5$ | $874863/83333000$ |
| $Q_6$ | $6759/8782400$ |
| $Q_{2,\mathrm{small}}$ | $24383/387072$ |
| $Q_{2,\mathrm{edge}}$ | $0$ (the actual term is retained; its contribution is lower order) |

Their sum is

$$
a_u=\frac{5421415744659378883}{43312326750000000000}
=0.12517027256355787\ldots.
$$

| Mass input for the actual source | Status of that mass input | Sufficient same-$R$ target | Strict margin $c-a_u-r$ |
| --- | --- | ---: | ---: |
| $c_{\mathrm{Lean}}=0.23650126254228$ | Sharpened actual arithmetic mass bridge is formalized | $r=0.1113$ | $0.000030989978722\ldots$ |
| $c_{\mathrm{paper}}=0.2411562777535514\ldots$ | Stronger paper arithmetic mass; an explicit input to the conditional assembly | $r=0.1159$ | $0.000086005189993\ldots$ |

The first row is not a fully formal six-price theorem merely because its mass input is formalized. The second row additionally uses the stronger paper mass input. **Neither row proves the displayed estimate for $R$.**

The rounded total $0.1254$ is useful for a different, more conservative budget. It cannot be paired with $r=0.1159$: $0.1254+0.1159=0.2413>c_{\mathrm{paper}}$. These new narrow margins also cannot absorb a mandatory fixed ledger loss of $0.0001$. The closure instead uses the existing ability to choose arbitrarily small fixed asymptotic errors. This changes the eventual threshold; it does not assert a new effective threshold.

## Further paper coverage inside the same remainder

Two disjoint partner subfamilies have subsequent paper absolute-cost estimates:

- $\mathcal F_5$: two distinct small primes in $[N^{.00074},N^{.00076}]$ and three distinct primes greater than $N^{.01}$, with all five primes distinct; eventual price $0.008$.
- $\mathcal F_6$: $m=\ell_1\ell_2x_1x_2x_3x_4$ in the original reflected shell and unit set, with six distinct primes, $2<\ell_1<\ell_2\le N^{.001}$ and $x_i>N^{.01}$; eventual absolute price $0.0535$.

These are estimates for actual original-kernel subterms. They are not estimates for isolated Vaughan components. The six-prime family includes the earlier narrow six-prime window; its $0.0535$ price replaces that covered window's $0.00005$ price.

Define $R_{\mathrm{rest}}=R-Q(\mathcal F_5)-Q(\mathcal F_6)$ using the actual signed subterms. The sufficient conditions become

| Chosen mass channel | Further sufficient estimate |
| --- | --- |
| Sharpened formal source mass, conditional six-price inputs | $R_{\mathrm{rest}}\le0.0498\,P_J/L$ |
| Stronger paper source mass, conditional six-price inputs | $R_{\mathrm{rest}}\le0.0544\,P_J/L$ |

The equalities $0.008+0.0535+0.0498=0.1113$ and $0.008+0.0535+0.0544=0.1159$ are exact. Removing a positive-price subterm **uses** available budget. No bound for the whole $R_{\mathrm{rest}}$ has been proved.

An additional existing paper payment covers the three-prime strip with least relative prime exponent in $[.319,.32)$. It removes the **actual composite-source positive cost**, with upper coefficient `.0265`; the corresponding prime-source credit stays in the residual. This is an estimate for the literal strip, not the difference between two upper-bound prices. If $D_{3,\mathrm{strip}}$ denotes that actual cost and

$$
R_{\mathrm{last}}=R_{\mathrm{rest}}-D_{3,\mathrm{strip}},
$$

the sufficient residual targets become `.0233` for the sharpened formal mass channel and `.0279` for the stronger paper mass channel. The new literal terminals are `goldbach_of_actual_F5F6_D3strip_0233` and `goldbach_of_actual_F5F6_D3strip_0279`. They retain the strip price as an explicit `ScaledUpperAt` premise. Neither full estimate for $R_{\mathrm{last}}$ has been proved; changing the residual and its threshold is not a proof that the residual has become small.

## Technical route and the remaining mathematical step

1. Keep the actual source. The sharp height $|F_N(n)|\le(548/5)\log n$ and the source roughness implication $F_N(n)\ne0\Rightarrow p\mid n\Longrightarrow n<p^8$ improve the source-side contracts. Source roughness does not imply that the reflected partner is rough.
2. Sum complete Möbius divisor fibers before estimating them. Pair complementary divisors at the original hard cutoff; selected Type II boxes do not inherit a complete-fiber identity.
3. For the six-prime family, retain the even-rank complementary tent kernel rather than its maximum. Its exact area is $ab$, which cancels the $1/(ab)$ density of the two small-prime axes.
4. Treat the smallest-prime endpoint with an independent integer two-root sieve. The actual local-factor ratio is at most $(8/3)(1+O_\gamma(N^{-\gamma}))$. Its error is uniform in the small endpoint parameter.
5. Apply whole-partner prime-product BV to each fixed-positive-power middle region, retaining the full finite center. First fix the endpoint parameter, then let $N$ tend to infinity, and only then take the infimum over that parameter.
6. Assemble the exact paid terms and a genuinely small one-sided remainder estimate with a strict positive margin. The last remainder estimate is the unresolved step.

The remainder still includes the open semiprime bulk and its composite-source credit, complementary three- and four-prime regions and their prime-source credits, other five- and six-prime shapes, and unpaid higher partner ranks. The source's factor-rank bound is not a partner-rank bound. Single-box $O(N/\log N)$ estimates with large constants do not supply this joint small constant.

## Verification scope

The existing verification scopes stay separate:

| Material | Existing scope |
| --- | --- |
| Baseline `lean/` | 430 modules; complete owned-declaration audit, including 46,047 public theorems and 47,566 owned declarations |
| Fractional marking | 64 modules; compilation, freshness and printed-declaration transitive axiom checks |
| Actual Type II supplement | 23 modules; all 432 owned declarations, including 368 theorems, audited; 11 required Fractional dependencies rebuilt |
| This supplement | Verified: 13 owning modules; all 344 owned declarations (280 theorems, 40 private); 23 required dependencies freshly rebuilt |
| New six-price analytic improvements, stronger paper mass, $\mathcal F_5$ and whole $\mathcal F_6$ asymptotics | Paper results; finite numerical certificates do not replace analytic Lean proofs |

The 11 rebuilt dependencies are a subset of the existing 64 Fractional modules. They are not an additional independent supplement. The older source-height and support statements in the Type II release keep their original scope.

The [fresh verification report](verification/verification.json) and [source manifest](verification/source_manifest.json) bind this run to the distributed source bytes.

Only `propext`, `Classical.choice` and `Quot.sound` are allowed in the formal audits. The old audits do not automatically cover new modules, paper proofs or scripts.

To reproduce this supplement's check, retain the full repository layout and use [verify_remainder.py](lean/verify_remainder.py) from this supplement's `lean/` directory:

```sh
python verify_remainder.py --base /path/to/already-built-baseline/lean --lean-bin /path/to/lean
```

The baseline must match the checkout's complete owned Lean source inventory byte for byte and use the pinned dependencies. The verifier checks its native Lake freshness without rebuilding it. It freshly compiles this supplement and the required checked-in TypeIIDefects/Fractional dependency closure into a new isolated output directory. Development supplement caches are not on its Lean search path. The shared Type II verifier infrastructure is itself hash-guarded. Every declaration owned by the exact new module names is audited, including private/generated declarations, regardless of its declaration namespace.

The report records full types, transitive axiom sets and direct kernel safety checks, with source, dependency artifact and executable hashes checked before and after. Report paths are repository-relative or portable labels; no installed runtime or machine-specific base path is required by the script source.

The included source bridges are [SourceHeightSharp](lean/SourceHeightSharp.lean), [SourceRankCaps](lean/SourceRankCaps.lean), [TypeIIHeightSharp](lean/TypeIIHeightSharp.lean), [RankTaggedTypeII](lean/RankTaggedTypeII.lean), [SourceRoughEight](lean/SourceRoughEight.lean), [SmallPrimeCompression](lean/SmallPrimeCompression.lean), [CentralHighMoment](lean/CentralHighMoment.lean) and [SupportInteriorFinite](lean/SupportInteriorFinite.lean). These prove their stated source, finite coefficient, moment or support identities and inequalities; they do not assert the outstanding global analytic residual estimate.

The four finite paper checks [root_verify_exact_tent.py](certificates/root_verify_exact_tent.py), [verify_f6_full_small_end.py](certificates/verify_f6_full_small_end.py), [verify_f6_small_prime_envelope.py](certificates/verify_f6_small_prime_envelope.py) and [verify_sharp_source_mass.py](certificates/verify_sharp_source_mass.py) check the indicated geometry, local factors, rational constants and the stronger paper source-mass certificate arithmetic. They do not certify the BV, PNT or asymptotic sieve arguments.

Even after a complete eventual remainder estimate, a proof for **every even integer at least four** also needs the finite initial interval below a valid common threshold. No unspecified finite interval is certified here.
