# The same six payments and the conditional existence budget

Date: 2026-12-05.

This document fixes the actual partition and the numerical inputs used in the research ledger. It records paper estimates and their methods; it is not a proof of the complete remainder bound. Numerical arithmetic, paper analytic arguments and Lean coverage are separate claims.

## 1. One source, one cutoff, one remainder

Use the same shell $J_N$, $L=\log N$, $P_J=\mathfrak S(N)|J_N|$, actual signed source $F_N$, target-unit projection, source region, square correction and fixed original cutoff $K_N$ as in [the six-prime note](F6_COMPLETE_SMALL_PRIMES.md). Let

$$
\Pi_N(n)=\mathbf1_{J_N}(n)\mathbf1_{(n,N)=1}\log n\,\mathbf1_{n\ \mathrm{prime}},
\quad B_N(n)=\Pi_N(n)-F_N(n)\ge0,
\quad b_-(m)=\max\{-b_{K_N}(m),0\}.
$$

All partner factorizations below use distinct primes. Let $\mathcal T_{k,\beta}$ denote partners with exactly $k$ prime factors and every factor at least the partner's own $m^\beta$, with the original reflected shell and $(m,N)=1$. This threshold is not replaced by $N^\beta$ at finite $N$.

Define the two positive costs

$$
D_{k,\beta}(N)=\frac1L\sum_{\substack{n+m=N\\m\in\mathcal T_{k,\beta}}}
B_N(n)b_-(m),
$$

and the two whole signed terms

$$
Q_5(N)=\frac1L\sum_{m\in\mathcal T_{5,1/6}}F_N(N-m)b_K(m),
\quad
Q_6(N)=\frac1L\sum_{m\in\mathcal T_{6,2/15}}F_N(N-m)b_K(m).
$$

For the two semiprime terms write $m=pr$, $p<r$, and define

$$
Q_{2,\mathrm{small}}(N)=\frac1L
\sum_{\substack{pr\in N-J_N\\p\le N^{1/64},\ r\ge K_N\$pr,N)=1}}
F_N(N-pr)b_K(pr),
$$

$$
Q_{2,\mathrm{edge}}(N)=\frac1L
\sum_{\substack{pr\in N-J_N\\p<r<K_N\$pr,N)=1}}
F_N(N-pr)b_K(pr).
$$

In the small term $b_K(pr)=\log p$. The edge is a separate whole signed term, not the ordinary ledger error.

The **same six-term remainder** is defined by the exact algebraic partition

$$
\mathrm{Paid}=D_{3,.32}+D_{4,.22}+Q_5+Q_6+Q_{2,\mathrm{small}}+Q_{2,\mathrm{edge}},
\qquad R=\mathcal C_H-\mathrm{Paid}.
\tag{1.1}
$$

Here $\mathcal C_H$ is the original complete centered core; its center is retained once. The six actual terms are disjoint by partner factor count, with the semiprimes split by $r<K_N$ and $r\ge K_N$. The three-prime and four-prime payments remove only $B_Nb_-$. Their prime-source negative credits remain in $R$. By contrast, each $Q$ removes its entire signed contribution, including its internal negative credit. The remainder is therefore not assumed nonnegative.

## 2. The six price inputs

Every limsup below takes $N$ through even integers with all source/cutoff/shell parameters fixed. The price is the upper bound for $L\times\text{actual term}/P_J$, not the actual term itself.

| Actual term | Actual domain removed | Unrounded rational limsup bound | Convenient eventual bound | Method | Proof status/source |
| --- | --- | --- | --- | --- | --- |
| $D_{3,.32}$ | Whole negative source; three-prime partner, minimum at least $m^{.32}$; cost $B_Nb_-$ | $2207934023/62500000000=.035326944368$ | $.0354$ | Positive source marking, both sieve directions, variable high-cofactor sieve depth | Prior paper source-partition and partner-optimization proof, summarized in Section 3; not certified analytically by the F6 programs |
| $D_{4,.22}$ | Whole negative source; four-prime partner, minimum at least $m^{.22}$; cost $B_Nb_-$ | $7790937279/500000000000=.015581874558$ | $.0156$ | Same source partition; actual regular kernel $b_-\le\tfrac12\log m$, pair thin part paid separately | Prior paper partner-optimization proof and integer thin-pair proof; same scope qualification |
| $Q_5$ | Whole signed five-prime term, minimum at least $m^{1/6}$ | $874863/83333000$ | $.0105$ | Positive original kernel, full-partner mass and prime-source sieve | Prior paper five-prime polynomial-mass proof; Section 4 |
| $Q_6$ | Whole signed six-prime term, minimum at least $m^{2/15}$ | $6759/8782400$ | $.0008$ | Complementary triples reduce regular kernel bound from $6\log m$ to $\log m$; thin triples paid separately | Prior paper six-prime kernel/chord-mass proof; Section 4 |
| $Q_{2,\mathrm{small}}$ | Whole signed semiprime term, $p\le N^{1/64}$, $r\ge K_N$ | $24383/387072$ | $.0630$ | Keep the true semiprime partner, sieve the prime source | Prior paper complete-partner switching proof; Section 5 |
| $Q_{2,\mathrm{edge}}$ | Whole signed semiprime term, $r<K_N$ | $0$ | Any fixed positive price, e.g. $.0001$ | Absolute thin-region estimate $o(P_J/L)$ | Prior integer two-form thin-edge argument; Section 5 |

The convenient eventual prices sum to

$$
.0354+.0156+.0105+.0008+.0630+.0001=.1254.
\tag{2.1}
$$

For the stronger budget row one must instead use the unrounded limsup inputs. Their exact sum is

$$
a_u=\frac{5421415744659378883}{43312326750000000000}
=.12517027256355787\ldots.
\tag{2.2}
$$

The zero in the last row sharpens its price; it does not remove the actual edge term from (1.1). A limsup bound is not asserted to hold exactly at every finite $N$; the final strict mass margin absorbs its asymptotic slack.

## 3. Why the two positive source costs have these domains and directions

The actual nonzero negative source splits into three disjoint parts:

$$
B_N=B_{\mathrm{bal},3/4}+B_{\mathrm{hi},3/4}+B_{\ge5}.
$$

The first has three or four source primes and largest coordinate below $7/16$; the second has three or four source primes and largest coordinate above $9/16$; the last has five to seven source primes. These are consequences of the original source's excluded subset-sum band, not extra masks assumed to inherit the source BV theorem.

For the balanced part the positive affine mark

$$
r(t)=\frac{13t-1}{5},\qquad t\in(1/8,7/16),
$$

sums to 2 on three-prime sources and $9/5$ on four-prime sources. These dominate their actual negative weights. Keep the whole nonnegative partner as the ordinary BV source and sieve the marked source cofactor. The actual finite $\log n/L$ endpoint is padded in the correct upper-bound direction before replacing it by its limiting value 1. The affine price has the exact expression

$$
F_{\mathrm{aff}}=(13+32\log2+4\log(8/7))/5
\le7.142967069684.
$$

For high three-/four-prime sources, keep the short cofactor $b$, and use

$$
R_b=\left\lfloor\min\left(N^{1/8-\sigma},N^{1/4-\sigma}/\sqrt b\right)\right\rfloor,
\quad \sigma=10^{-6}.
$$

Then $bR_b^2\le N^{1/2-2\sigma}$. All short-cofactor primes exceed the sieve primes, so the large-prime part of a modulus recovers the short cofactor; the remaining fixed divisor weights are paid by weighted ordinary BV. Partner/source prime coincidences require the full-center correction and are not excluded by fiat. Positive interpolation of the actual high-source envelope gives

$$
H_3\le1.993559831955,\qquad H_4\le.444458667122.
$$

For the higher-rank part use its previously proved **actual arithmetic** mass bound

$$
d_{\ge5}=.00250981664666,
$$

and a positive hinge mark on the partner primes. Here the partner lower bounds $.32$ or $.22$ exceed $1/6$, so the remaining partner factors genuinely pass the selected cofactor sieve. This is not an argument for the new small-prime F6 family, whose thresholds differ.

For $c_3=1$, $c_4=1/2$, the paper price has the form

$$
c_k\left\{I_{k,\beta}
\left[\frac{F_{\mathrm{aff}}}{1-32\sigma}+H_3+H_4\right]
+4d_{\ge5}J_{k,\beta,\lambda}
\frac{1-2\lambda}{1-2\lambda-4\sigma}\right\}.
\tag{3.1}
$$

The parameters are $\lambda=1039/3000$ for $k=3,\beta=.32$, and $\lambda=7/25$ for $k=4,\beta=.22$. The positive reciprocal-simplex and hinge-integral upper bounds used are

$$
I_{3,.32}\le\frac{3604282734863}{10^{15}},\quad
J_{3,.32}\le\frac{79042556422592}{10^{15}},
$$

$$
I_{4,.22}\le\frac{38684553}{12374140625},\quad
J_{4,.22}\le\frac{7536332371}{62500000000}.
$$

These are prior paper interpolation certificates for positive integrals. Substitution with upward rational rounding gives the first two table entries. The fourth-factor kernel half-bound is used only outside the real pair strip $m/K\le d\le K$; that strip has a separate absolute $o(P_J/L)$ estimate by integer two-form sieving and a reciprocal prime interval of logarithmic width. No difference of two upper bounds is used to price a complementary band.

The provenance is the 2026-12-05 paper arguments for the two-direction whole-source sieve and the same-domain partner-coefficient optimization. This export states their exact analytic input and method; it does not claim that the three finite F6 programs reprove these prior estimates or that a scalar Lean theorem discharges them.

## 4. Five and six primes: retain the original kernel

For five distinct primes, each at least $m^{1/6}$, the original kernel is eventually nonnegative and at most $3\log m$. Thus $F_N\le\Pi_N$ gives a legitimate prime-source upper bound for the entire signed term. The whole-partner $\log m$-mass is bounded by a positive degree-20 per-axis geometric polynomial on the simplex:

$$
I_5\le874863/10^9.
$$

The sign of the kernel is established before applying this inequality. A prime-source sieve with $R=N^{1/4-\sigma}$ gives

$$
\limsup\frac{LQ_5}{P_J}
\le\frac{3(874863/10^9)}{1/4-10^{-6}}
=\frac{874863}{83333000}.
$$

For six distinct primes, each at least $m^{2/15}$, the finite kernel is

$$
b_K(m)=\sum_{\substack{D\mid m\\D\ \mathrm{has\ three\ factors}\\D<K}}\log D-4\log m.
$$

Outside the genuine triple strip, the 20 triples form ten complementary pairs, with exactly one smaller-than-$K$ member in each pair. Each selected log is at most $(\log m)/2$, giving $0\le b_K\le\log m$. The strip is paid absolutely before using this improved bound. A maximum-prime free axis, integer two-form sieve and a marked complementary triple show that its entire contribution is $o(P_J/L)$.

The sorted six-prime mass has the positive chord bound

$$
I_6\le3386259/17600000000.
$$

For completeness, the chord method writes $u_i=\beta(1+tx_i)$, $\sum x_i=1$, and $P=\prod(1+tx_i)$. Since $P_{\min}=1+t\le P\le P_{\max}=(1+t/k)^k$, convexity gives

$$
\frac1P\le\frac1{P_{\min}}-
\frac{P-P_{\min}}{P_{\min}P_{\max}}.
$$

Integrate its finite expansion using the exact Dirichlet moments. The prime-source sieve then gives $\limsup LQ_6/P_J\le6759/8782400$. This is the old rough six-prime region, not the new F6 region with two primes at most $N^{.001}$.

## 5. Semiprime switching and its limit

In the small semiprime domain the original kernel is $\log p\ge0$; first use $F_N\le\Pi_N$. For fixed $0<\eta<d<1/2$, keep the actual true-prime partner $m=pr$ with $N^\eta<p\le N^d$, and use the positive source

$$
W_N(m)=\log m\,\frac{\log p}{L}
\mathbf1_{m=pr}\mathbf1_{m\in N-J_N}\mathbf1_{(m,N)=1}.
$$

Its actual mass is at most

$$
\left(\int_\eta^d\frac{da}{1-a}+o(1)\right)|J_N|.
$$

Use its ordinary prime-product BV and sieve the source prime, preserving $r$'s true primality. The source-to-partner log ratio is $1+O(1/L)$. The remaining $p\le N^\eta$ domain is bounded directly by the prior actual small-prime estimate $-2\log(1-2\eta)$; it is not obtained by subtracting signed upper bounds. First fix $\eta,\sigma$, let $N$ tend to infinity, and then take the infimum as $\eta,\sigma\downarrow0$. This gives

$$
\limsup\frac{LQ_{2,\mathrm{small}}(d)}{P_J}
\le-4\log(1-d).
$$

At $d=1/64$, a positive log-series tail yields

$$
-4\log(63/64)
\le4\left[\frac1{64}+\frac{(1/64)^2}{2}
+\frac{(1/64)^3}{3(1-1/64)}\right]
=\frac{24383}{387072}<.0630.
$$

The edge $r<K_N$ has $p\ge m/K_N$; both partner primes are confined to the original square-root logarithmic strip. The reciprocal marked-prime mass is $O(\log L/L)$. The existing integer two-form sieve, the actual source roughness and height, and all cofactor-row errors give the absolute estimate $o(P_J/L)$. This explains its zero limsup input while retaining the actual edge term in (1.1).

The full remaining semiprime positive upper envelope has price $4\log2$, which is much larger than the open remainder budget. This switching estimate does not prove a lower bound for the negative-source semiprime credit and does not close the semiprime remainder.

## 6. The source-mass input is separate

For any actual mass input $c$ and paid limsup input $a$, the original ledger with ordinary errors at arbitrary inverse-log precision gives

$$
\liminf\frac{R_{\mathbb P,J}}{P_J}
\ge c-a-r
$$

**if** the same original remainder has an eventual upper bound $R\le rP_J/L$. One needs a strictly positive gap $c-a-r$. This implication does not prove that remainder bound.

Three mass levels must not be conflated:

- The baseline certified arithmetic mass is $c_*=2925995311963/12500000000000=.23407962495704$.
- The previously compiled sharpened arithmetic mass is $c_{\mathrm{Lean}}=.23650126254228$. It is an actual-source mass theorem, not a continuous-density equality. Its precise release coverage is the formal scope record, not the numerical comparison here.
- The newer paper input is

  $$
  c_{\mathrm{paper}}=
  \frac{2525476736942864594536223472245706227658319768141223470820071}
  {10472365722628063936316275515825590730134687643000000000000000}
  =.2411562777535514\ldots.
  \tag{6.1}
  $$

  The complete paper argument is exported in [SHARP_SOURCE_MASS](SHARP_SOURCE_MASS.md): direct balanced/high rank-three losses, the actual rank-four through rank-seven selected-leaf bounds, prime-product PNT and unit deletion. That note includes a self-contained exact rational integral computation. The bound is not derived by F6 or by a numeric JSON file; its new analytic specialization has not thereby become a Lean theorem. It remains an explicit mass premise of the stronger formal closure. No difference of two loss upper bounds is used to manufacture an improved actual mass.

With $c_{\mathrm{paper}}$ and (2.2),

$$
c_{\mathrm{paper}}-a_u=.11598600518999354\ldots,
\quad
c_{\mathrm{paper}}-a_u-.1159=.00008600518999354\ldots>0.
\tag{6.2}
$$

Thus $R\le.1159P_J/L$ is a sufficient **unproved hypothesis** in that paper-input row. All ordinary errors must be treated as $o(P_J)$; retaining a fixed $.0001P_J$ loss would exceed the margin in (6.2).

**The rounded total $.1254$ and target $.1159$ are incompatible:** their sum is $.2413>c_{\mathrm{paper}}$. With rounded prices, use a smaller sufficient target such as $.1157$. With $c_{\mathrm{Lean}}$ and unrounded prices, the corresponding sufficient target is $.1113$. None of these rows proves its hypothesis.

## 7. Moving the two new actual families

Let $Q_{F5}$ be the whole actual signed five-prime narrow-family term, with two distinct small primes in $[N^{.00074},N^{.00076}]$, three remaining primes above $N^{.01}$, and the original shell/unit/kernel. Its prior paper absolute price is $.008P_J/L$. Its proof uses the original $A$-fiber boundary, $|b_K|\le\log m$, a positive five-prime mass bound $475000/53151919209$, and source rough8/height. It is not a price for a Vaughan component. This estimate is a separate input to the budget row; the F6 certificates do not establish it.

Let $Q_{F6}$ be the actual signed term from [the complete small-prime F6 theorem](F6_COMPLETE_SMALL_PRIMES.md). Its absolute price is $.0535P_J/L$. Both families lie outside the corresponding previously paid rough partner regions and are disjoint by factor count. Define

$$
R_{\mathrm{rest}}=R-Q_{F5}-Q_{F6}.
$$

Then eventually

$$
R\le R_{\mathrm{rest}}+(.008+.0535)P_J/L.
$$

Under the $c_{\mathrm{paper}},a_u$ row, the new sufficient hypothesis is therefore

$$
\boxed{R_{\mathrm{rest}}\le.0544P_J/L,}
\qquad .008+.0535+.0544=.1159.
\tag{7.1}
$$

This consumes budget. It does not increase the old allowance and does not prove (7.1). In the $c_{\mathrm{Lean}},a_u$ row, the analogous residual target is $.0498$; with the rounded-price paper row $.1157$, it is $.0542$.

The remaining semiprime signed term, three-/four-prime complements and their retained negative credits, other five-/six-prime shapes and higher layers are still present. Even a future eventual core bound would establish eventual Goldbach first; a separate valid finite-range argument is needed for all even integers at least four. No effective common threshold or new finite-range verification is asserted here.

## 8. Formalization and reproducibility boundary

The source height, source roughness and existing baseline distribution/sieve components have their own Lean declarations and verification records. New scalar arithmetic or a theorem taking the mass/BV/price/remainder bounds as parameters must retain those hypotheses in its published type. A standard-axiom list alone does not turn a conditional assembly theorem into an end-to-end analytic proof.

The four Python programs in [certificates](../certificates/) are portable standard-library finite checks. The fourth reproduces the positive source-mass integral enclosures, whose analytic transfer is supplied by [SHARP_SOURCE_MASS](SHARP_SOURCE_MASS.md). The programs themselves establish neither the six analytic price inputs nor the arithmetic source-mass theorem, (7.1), the full reflected-core bound, or Goldbach. The release's README and formal scope report must identify exactly which new finite lemmas and conditional assemblies were actually compiled.
