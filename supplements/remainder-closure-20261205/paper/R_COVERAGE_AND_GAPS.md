# Coverage of the current actual remainder and the estimates still missing

Date: 2026-12-05.

This is a coverage ledger for the **same** original source, shell, unit projection, hard cutoff and native normalization. It distinguishes a paper bound, a finite numerical check, a conditional formal interface and an open estimate. It does not assert a complete Goldbach proof.

## 1. Exact objects and what has been removed

Use the notation of [SIX_PAYMENT_ESTIMATES](SIX_PAYMENT_ESTIMATES.md). The six actual terms are

$$
\mathrm{Paid}_6=D_{3,.32}+D_{4,.22}+Q_5+Q_6+Q_{2,\mathrm{small}}+Q_{2,\mathrm{edge}},
\qquad R=\mathcal C_H-\mathrm{Paid}_6.
$$

They are finite arithmetic sums. Their six unrounded paper upper prices sum to

$$
a_u=5421415744659378883/43312326750000000000.
$$

The convenient rounded total is $.1254$. Only $a_u$, together with the stronger paper mass and arbitrarily small ordinary errors, supports the sufficient target $.1159$. The estimates for $R$ are **not** supplied by its definition.

The later actual signed subterms $Q(\mathcal F_5)$ and $Q(\mathcal F_6)$ have paper absolute upper prices $.008$ and $.0535$. Define

$$
R_{\mathrm{rest}}=R-Q(\mathcal F_5)-Q(\mathcal F_6).
\tag{1.1}
$$

The new F6 family is the [complete two-small-prime family](F6_COMPLETE_SMALL_PRIMES.md), including fixed small primes. It replaces its earlier narrow-window price. Both F5 and F6 lie in the corresponding complements of the old rough five-/six-prime payments. They are disjoint by partner rank.

Under the stronger paper source mass, the still-open sufficient target is

$$
R_{\mathrm{rest}}\le .0544P_J/L.
\tag{1.2}
$$

Under the already formalized sharpened source mass, using the same paper price inputs, the analogous target is $.0498$. These are distinct input channels. Neither whole-residual inequality has been proved.

## 2. A literal rank decomposition of the unpaid part

Every sum in this section is over the original reflected shell and unit set, with its factor $1/L$. Let $\Omega(m)$ count prime factors with multiplicity; only squarefree partners contribute to the original kernel. The source's bound on $\Omega(n)$ must not be substituted for a bound on $\Omega(m)$.

All rank statements below are on the same eventual cutoff range

$$
K_N^2>N,\qquad K_N<(1-\beta)N.
$$

It holds for the fixed positive cutoff exponent and all sufficiently large $N$. Each actual integer partner satisfies $m\ge(1-\beta)N$; no rounded integer endpoint is identified with an exact real minimum. Thus every **prime partner** $m$ exceeds $K_N$. Its original tail kernel is $\log m$, so the prime-partner tail cancels the original $F$-prime-pair term in the finite centered ledger. Non-squarefree partners have zero kernel. Consequently

$$
\mathcal C_H=E_{\mathrm{center}}
+\frac1L\sum_{\substack{m\in N-J_N\$m,N)=1\\m\ \mathrm{squarefree},\ \Omega(m)\ge2}}
F_N(N-m)b_K(m),
\tag{2.1}
$$

where the literal retained center is

$$
E_{\mathrm{center}}=
\frac{\mathfrak S(N)+\mathrm{centerCoefficient}(K_N,N)}L
\,\mathrm{center}(F,N).
$$

Its arbitrary-precision smallness is an existing ordinary-ledger result. This term has not been charged a second time or discarded by changing normalization.

For three and four partner primes define

$$
D_k=\frac1L\sum_{\Omega(m)=k}B_N(N-m)b_-(m),\qquad
P_k=\frac1L\sum_{\Omega(m)=k}\Pi_N(N-m)b_-(m),
$$

$$
E_k^+=\frac1L\sum_{\Omega(m)=k}F_N(N-m)b_+(m),
\qquad P_{34}=P_3+P_4.
$$

The exact identity $F=\Pi-B$ gives their contribution as $E_k^++D_k-P_k$. The known paper thin-part arguments give $|E_3^+|+|E_4^+|=o(P_J/L)$; they are different from the negative-source positive costs.

Define the following **actual** residual blocks:

| Block | Exact partner/source domain and sign retained | Current status |
| --- | --- | --- |
| $Q_{2,\mathrm{bulk}}=U_2-V_2$ | Distinct primes $m=pr$, $p<r$, $p>N^{1/64}$, $r\ge K_N$; $U_2=\sum\Pi\,b_K/L$, $V_2=\sum B\,b_K/L$, and $b_K=\log p\ge0$ since $p\le\sqrt m<K_N$ in the common eventual range | The needed small **signed** upper bound is open. The negative composite-source credit $V_2$ has not been given a sufficient pointwise-in-$N$ lower bound |
| $D_3^c$ | $B_Nb_-/L$ for three-prime partners with minimum $<m^{.32}$ | Entire complement not paid. When the largest prime $r\ge K_N$, its other cofactor is $m/r<K_N$ in the common eventual range, giving zero kernel. This eventual support reduction is not a statement for arbitrary finite cutoffs or a complete cost bound |
| $D_4^c$ | $B_Nb_-/L$ for four-prime partners with minimum $<m^{.22}$ | Entire complement not paid. Kernel zero rows may be removed, but the rough-region half-kernel and sieve hypotheses cannot be extended to all smaller factors without proof |
| $Q_5^c$ | Whole signed five-prime partners outside $\mathcal T_{5,1/6}$ and outside $\mathcal F_5$ | Remaining shapes not paid; both kernel signs and their source credits stay in this block |
| $Q_6^c$ | Whole signed six-prime partners outside $\mathcal T_{6,2/15}$ and outside the full $\mathcal F_6$ | The new F6 estimate covers a substantial specified family, not this entire complement |
| $Q_{\ge7}$ | Whole signed sum over all squarefree partners with at least seven primes | No complete joint small-constant bound. Source rank at most seven does not truncate this partner sum |
| $-P_{34}$ | Prime-source negative-kernel credit from **all** three-/four-prime partners, including the paid positive-cost regions | Retained once. Its required quantitative joint use is not supplied by a positive upper sieve |
| $Z=E_{\mathrm{center}}+E_3^++E_4^+$ | The literal ordinary center and the two positive-kernel thin contributions | Existing ordinary/formal center control plus prior paper thin estimates; $Z=o(P_J/L)$. No fixed mandatory $.0001P_J$ loss is needed |

With these definitions the exact eventual rank ledger is

$$
\boxed{
R_{\mathrm{rest}}=Z+Q_{2,\mathrm{bulk}}+D_3^c+D_4^c+Q_5^c+Q_6^c+Q_{\ge7}-P_{34}.
}
\tag{2.2}
$$

The definitions of $Q_5^c,Q_6^c$ already remove F5 and F6; no extra subtraction is made in (2.2). A direct bound for one positive block is sufficient only after its price is included in the same ledger. The desired estimate concerns the signed total, so it need not require a separate nonnegative allowance for every displayed summand.

## 3. Relevant existing partial estimates that must not be lost

The local research record contains further estimates beyond the selected six payments. They are useful with explicit changes of the remaining sum; most do not automatically improve the current total allowance.

### A directly paid three-prime strip

The positive cost with minimum-prime exponent in $[.319,.32)$ has a prior direct whole-negative-source sieve proof. Its price is $.0266$ with the earlier actual loss mass. Inserting the stronger actual loss bound from [SHARP_SOURCE_MASS](SHARP_SOURCE_MASS.md) into the **same proved formula** gives

$$
\limsup\frac{L D_{3,[.319,.32)}}{P_J}
\le\frac{100D_{\mathrm{new}}}{2871}<.0265.
\tag{3.1}
$$

This is obtained by directly keeping that positive strip, not by subtracting two nested-family upper bounds. It retains the corresponding prime-source credit in $-P_{34}$. If this additional actual positive term is removed from $R_{\mathrm{rest}}$, the paper sufficient target becomes $.0544-.0265=.0279$ for the newly defined remaining sum. This does not prove that new sum is at most $.0279$.

### Overlapping alternative partner families

The following are prior paper alternatives; they require replacing the overlapping actual payment:

| Alternative | Available paper price | Correct use |
| --- | ---: | --- |
| Three-prime minimum at least $m^{.31}$ | $.1074$, improved from $.135$ | Replaces the entire $D_{3,.32}$ payment and changes $R$; do not add it, and do not use the difference of prices as a strip bound |
| Four-prime minimum at least $m^{.20}$ | $.0901$ | Replaces the overlapping $D_{4,.22}$ coverage |
| Four-prime minimum at least $m^{3/16}$ | $.1796$ | A still wider replacement, not a second disjoint fee |
| Full F6 with four large factors above $N^{.005}$, instead of $N^{.01}$ | $.0749$ | Includes the current F6 family, so replaces its $.0535$ price. With F5, the paper residual target is $.0330$ |
| Full F6 with a different small-prime cutoff $\delta$ | For $\delta=.0008$, $.0342$; for $.0011$, $.0648$, with $\gamma=.01$ | Smaller price covers less; larger price covers more. There is no price-only optimization of the complete signed residual |

The broader four-prime prices precede the later same-domain coefficient refinements. This ledger records the available proved prices, not an unproved proportional improvement of them. These alternatives are not additional estimates already contained in the selected six-term total $a_u$.

### Semiprime positive switching

For a fixed minimum-prime exponent interval $[a,b]\subset(0,1/2)$, the complete-partner method bounds the prime-source positive envelope by

$$
4\log\frac{1-a}{1-b}\frac{P_J}L.
$$

Applied to the whole unpaid interval $(1/64,1/2)$, its coefficient is $4\log(63/32)=2.709595\ldots$, far above $.0544$. It is a valid positive upper estimate, not the missing signed estimate for $U_2-V_2$. Extending the small semiprime payment to a larger fixed cutoff consumes the corresponding price; it does not create a lower bound for $V_2$. If only the positive part is separately charged, the negative credit must stay in the residual.

## 4. Existing Type II work and its relation to this ledger

The canonical complete low-product payout, its dyadic aggregation, and original-source support/height bounds are useful proved bridges. They do not identify a new disjoint price in (2.2) without the exact same-parameter Vaughan-to-original-kernel assembly.

Likewise, complete rough-quotient aggregation can produce a large negative local credit on a specified outer-prime window. Its complementary nonrough complete-divisor coefficient has both signs. The local rough credit cannot be added to the original $R$ budget while leaving that complement or a mismatched Type I decomposition unaccounted for.

Whole fixed-multiplier near-diagonal rough partner witness families have lower-order paper bounds. They should not be attacked again as if unpaid single boxes. Summing across a positive-width exponent region can restore the $P_J/L$ scale; the far off-diagonal and nonrough signed remainder is not thereby paid.

The older semiprime-eliminating kernel identities are also genuine results, but their new long-coefficient/high-factor terms must travel with them. Changing a nonnegative prime source to this signed source, changing the hard cutoff, or changing a wheel normalization does not preserve the same remainder automatically.

## 5. Current formal coverage versus open analytic assertions

The release's literal six definitions match the current chosen payments: slots 0 and 1 are $B_N\max(-b_K,0)/L$; the other four are full signed sums. The semiprime masks use $\min p\le N^{1/64}$, $K\le\max p$ for the small part, and the strict $\max p<K$ edge. This preserves the hard endpoint split.

The formal `partnerKernel` is the strict-head representation. The current module proves globally that it equals `partnerTailKernel - primeWeight`, and proves its equality with the original tail on nonprime partners. It also proves the exact finite `actualCore_eq_partnerSum_add_center`; the single center in (2.1) is therefore an actual formal bridge, not an informal replacement.

The current `F5Region` and `F6Region` are literal factorization predicates intersected with the unpaid six masks. Their unpaid status and mutual disjointness are proved. `actualF5PartnerSum`, `actualF6PartnerSum`, their exact remainder and the `.0498`/`.0544` conditional wrappers are implemented. The corresponding paper families agree with this unpaid intersection eventually; their absolute paper estimates also upper-bound the intersected signed subterms directly.

Likewise `D3StripRegion`, its literal negative-source positive cost, its unpaid status and the further exact residual are implemented. Conditional `.0233` and `.0279` wrappers preserve the separate `hstrip` analytic price input. These literal connections do not discharge the analytic price assumptions or the final residual estimate.

| Layer | What is established | What it does not establish |
| --- | --- | --- |
| Existing baseline and source modules | Actual source, ordinary ledger/center/tail, arithmetic mass at the stated formal level, height/roughness, finite support/identity results | The final signed upper bound in (1.2) |
| `ActualSixPayments` / `SixPaymentClosure` | Global head/tail/prime identity and actual-core partner/center bridge; literal six payments, F5/F6 unpaid complements and D3 strip; conditional closures at `.1113`/`.1159`, `.0498`/`.0544` and `.0233`/`.0279` | The analytic `hprices`, `h5`, `h6`, `hstrip` hypotheses or the displayed final residual bounds |
| New paper F6 proof | The full specified six-prime family's absolute estimate $.0535$, including the uniform fixed-small-prime endpoint | Every six-prime complement or the complete residual |
| Finite Python certificates | Rational arithmetic, positive Taylor comparisons, local root examples and finite kernel examples | PNT, BV, sieve asymptotics, universal analytic estimates, or Goldbach |
| Stronger paper source mass | The arithmetic paper proof in [SHARP_SOURCE_MASS](SHARP_SOURCE_MASS.md) | A new Lean theorem for that stronger coefficient unless separately implemented and verified |
| Global research target | $R\le.1159P_J/L$, or after F5/F6 $R_{\mathrm{rest}}\le.0544P_J/L$, is a sufficient condition | Either whole-remainder estimate remains open |

The immediate missing mathematical result is a one-sided estimate for the exact signed sum (2.2), preserving $V_2$ and $P_{34}$, with every remaining partner region and the finite center retained. A proof of eventual Goldbach would still require a valid common threshold and separate coverage of the finite initial interval before it yields Goldbach for all even integers at least four.
