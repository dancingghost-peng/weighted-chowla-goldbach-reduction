# Paper inputs for the same-remainder Goldbach closure

Date: **2026-12-05** (Asia/Shanghai).

This note records the mathematical route behind the conditional [actual-remainder closure](README.md). An exact rational certificate checks arithmetic; an analytic argument supplies distribution, sieve and endpoint estimates; Lean coverage is stated separately. In particular, the whole-remainder upper bound remains open.

Detailed English arguments are included for the [six actual payments](paper/SIX_PAYMENT_ESTIMATES.md), [stronger actual source mass](paper/SHARP_SOURCE_MASS.md), [complete six-prime small endpoint](paper/F6_COMPLETE_SMALL_PRIMES.md) and [coverage audit](paper/R_COVERAGE_AND_GAPS.md). The [source-mass finite checker](certificates/verify_sharp_source_mass.py) certifies the displayed numerical arithmetic; the surrounding source identification, BV and PNT argument belongs to the paper proof.

## 1. One source, one cutoff, one remainder

Let $F_N$ be the original signed source with its original shell, retained composite support and target-unit condition. Let $L=\log N$ and $P_J=\mathfrak S(N)|J_N|$. The hard cutoff has the original form $K=\lceil\sqrt N(\log N)^C\rceil$, with $C$ fixed before $N$ tends to infinity. Endpoint inequalities retain their original strictness.

The native complete core includes the literal finite center. For this route define

$$
\begin{aligned}
\operatorname{Paid}_6&=D_{3,.32}+D_{4,.22}+Q_5+Q_6+Q_{2,\mathrm{small}}+Q_{2,\mathrm{edge}},\\
R&=\mathcal C_H-\operatorname{Paid}_6.
\end{aligned}
$$

The finite core bridge uses the strict head kernel $d<K$. Its full-domain relation to the complementary tail kernel $K\le d$ is `head = tail - primeWeight`, not unconditional equality of the two kernels. They coincide on composite partners, including every payment family here. The formal reindexing retains the full prime correction and the single actual finite center.

The $D_3,D_4$ families have respectively three and four distinct partner primes, each at least $m^{.32}$ and $m^{.22}$. Their removed terms are the positive costs of the composite source $B_{\mathrm{src}}=\Pi_N-F_N\ge0$. Their prime-source negative credits stay in $R$.

The $Q_5,Q_6$ families have respectively five and six distinct partner primes, each at least $m^{1/6}$ and $m^{2/15}$. These $Q$ terms are full signed original-source contributions. The small-semiprime and endpoint terms likewise retain the original signed arithmetic contribution. A credit already contained in a removed $Q$ cannot be subtracted from $R$ again.

This route uses the narrower $D_{3,.32}$ family. Historical ledgers using $D_{3,.31}$ have a different remainder. Their thresholds, and thresholds in wheel normalization, cannot be substituted into this ledger without proving the relevant identities and conversions.

## 2. The analytic price improvements

The following prices refer to the same actual families. They are paper analytic estimates, with the numerical components checked by exact finite calculations.

| Term | Earlier rounded price | Improved rounded price | Unrounded normalized limsup bound |
| --- | ---: | ---: | ---: |
| $D_{3,.32}$ | .044 | .0354 | .035326944368 |
| $D_{4,.22}$ | .0205 | .0156 | .015581874558 |
| $Q_5$ | .0126 | .0105 | $874863/83333000$ |
| $Q_6$ | .0064 | .0008 | $6759/8782400$ |
| $Q_{2,\mathrm{small}}$ | .0635 | .0630 | $24383/387072$ |
| $Q_{2,\mathrm{edge}}$ | .0001 | .0001 | $0$ |

For the high-source sieve, the radius depends on the short cofactor $b$:

$$
R_b=\min\!\left(N^{1/8-\sigma},\frac{N^{1/4-\sigma}}{\sqrt b}\right).
$$

This respects the joint modulus constraint $bR_b^2\le N^{1/2-2\sigma}$. Recovering the cofactor from the large-prime part of the expanded modulus allows the original weighted BV and full-center error to be paid together. It avoids charging all cofactors at the worst common sieve depth.

For $Q_6$, complementary triple divisors give a sharper original-kernel bound outside a separately paid thin cutoff strip. The argument uses complete complementary pairs and does not sum every triple at its maximum. For $Q_5$, positive polynomial majorants of the reciprocal simplex density are integrated exactly rather than evaluated at one worst vertex. For the small-semiprime family, the whole-partner switch yields $-4\log(1-1/64)$ before rational upper certification. The smallest-prime endpoint is handled separately, with the limit order retained.

The improved rounded total is $0.1254$. For the sharper closure use instead the exact sum

$$
a_u=\frac{2207934023}{62500000000}
+\frac{7790937279}{500000000000}
+\frac{874863}{83333000}
+\frac{6759}{8782400}
+\frac{24383}{387072}
=\frac{5421415744659378883}{43312326750000000000}.
$$

The endpoint term is still part of the finite payment; its normalized limsup is zero. The passage from six limsup bounds to the sum uses only finitely many terms and a common eventual threshold.

## 3. Source mass and strict positivity

The sharpened formal arithmetic source-mass input is

$$
c_{\mathrm{Lean}}=\frac{23650126254228}{10^{14}}.
$$

It comes from the actual integer composite loss, prime PNT and unit deletion. It is not an assumed equality with a continuous density profile. The stronger paper mass is

$$
c_{\mathrm{paper}}=
\frac{2525476736942864594536223472245706227658319768141223470820071}
{10472365722628063936316275515825590730134687643000000000000000}
=0.2411562777535514\ldots.
$$

The latter is not the conclusion of the older sharpened Lean mass theorem.

The ordinary ledger, with arbitrarily small fixed relative errors, implies

$$
\liminf\frac{R_{\mathbb P,J}}{P_J}\ge c-a_u-r
$$

if the actual mass input is $c$ and the same actual remainder eventually satisfies $R\le rP_J/L$. Thus

$$
\begin{array}{ll}
c_{\mathrm{Lean}}-a_u=0.111330989978722\ldots,&r=0.1113,\\
c_{\mathrm{paper}}-a_u=0.115986005189993\ldots,&r=0.1159.
\end{array}
$$

Both chosen targets leave strict positive slack. Neither is an established upper bound for $R$. The first still needs the six analytic price inputs; the second also needs the stronger paper mass input.

For example, choose the total mass, payment and ordinary-ledger error smaller than $(c-a_u-r)/2$. Then the prime-pair mass is at least $(c-a_u-r)P_J/2>0$ eventually. A fixed ledger allowance of $0.0001$ would exceed either displayed slack and is not used. Likewise $0.1254+0.1159>c_{\mathrm{paper}}$; the rounded price total cannot support that target.

## 4. Source height, roughness and complete fibers

The sharp actual-source height used in this route is

$$
|F_N(n)|\le H\log n,\qquad H=548/5=109.6.
$$

The source-side roughness bridge gives $n<p^8$ whenever $F_N(n)\ne0$ and $p$ is a prime divisor of $n$. The stronger support and height statements have independent formal source bridges; they do not automatically update every constant or geometry in the older Type II release. The rank-six pointwise improvement from $31$ to $28$ is a separate paper statement. A mass certificate obtained from direct arithmetic loss cannot be rescaled by $28/31$ without a new proof.

The small-prime method acts on **complete divisor fibers**. For squarefree $m=AB$, with at least two small prime factors in $A$, put

$$
G_A(t)=\sum_{\substack{a\mid A\\at<K}}\mu(a)\log(at).
$$

After the exact Möbius regrouping, the original kernel is supported on complementary cutoff fibers of the form

$$
b_K(m)=-\mu(m)\!
\sum_{\substack{t\mid B\\K/A\le t<K}}\mu(t)G_A(t).
$$

A small $A$ does not make the active original modulus short: $At\ge K>\sqrt N$. Estimates for an isolated Vaughan high component must be reassembled with their complementary components before being charged to $R$. The complete-fiber identity explains both the valid cancellations and that restriction.

## 5. The whole six-prime family

Fix $\delta=.001$ and $\gamma=.01$. Let $\mathcal F_6$ consist of actual partners

$$
m=\ell_1\ell_2x_1x_2x_3x_4\in N-J_N,
\quad 2<\ell_1<\ell_2\le N^\delta,
\quad x_1<x_2<x_3<x_4,
\quad x_i>N^\gamma,
$$

with all six primes distinct and $(m,N)=1$. There is **no fixed positive-power lower bound** on the two small primes. Define its literal original-kernel absolute cost by

$$
Q_{6,\mathrm{abs}}(N)=\frac1L\sum_{m\in\mathcal F_6}
|F_N(N-m)b_K(m)|.
$$

The paper proof gives

$$
\limsup_{\substack{N\to\infty\\2\mid N}}
\frac{LQ_{6,\mathrm{abs}}(N)}{P_J(N)}
\le\frac{828182125}{15500125998}
=0.05343067050595984\ldots<0.0535.
$$

Therefore $Q_{6,\mathrm{abs}}\le0.0535P_J/L$ for every sufficiently large even $N$. This is a paper analytic theorem, not a new Lean asymptotic terminal.

### Complementary tent and its exact area

On the regular region write the small coordinates relative to $\log m$ as $a\le b$ and put $w=\log t/\log m$. For this even partner rank, complementary fibers give the signed tent

$$
G_A(t)+G_A(B/t)=-2\log m\,T_{a,b}(w),
\qquad
T_{a,b}(w)=\max\{0,\min(a,\tfrac12-w,a+b-(\tfrac12-w))\}.
$$

Its integral is exact:

$$
\int_{1/2-a-b}^{1/2}T_{a,b}(w)\,dw
=a^2/2+a(b-a)+a^2/2=ab.
$$

Put $h=1/2-2\delta$. The sorted single/triple marker density is at most $\log^2(48)/(2h^2)$; the pair/pair density, including the exchange factor $1/2$, is at most $\log^2(49)/(2h^2)$. Integrating the actual kernel $2T$ yields a factor $ab$, which cancels the two-small-prime density $1/(ab)$. The remaining ordered small-coordinate triangle has area $\delta^2/2$. Sorting and exchange have already been paid; no extra factor $4$, $3$ or $6!$ is introduced.

### Fixed middle and uniform endpoint

For each fixed $\eta>0$, the middle $\ell_1\ge N^\eta$ uses whole-partner prime-product BV with the original full finite center, followed by the rough-eight one-dimensional source sieve. With $\rho=1/8-10^{-6}$ the resulting coefficient is

$$
\frac{H[(\log48)^2+(\log49)^2]\delta^2}{2\rho(1/2-2\delta)^2}.
$$

The lower endpoint $\ell_1\le N^\eta$ is handled by a separate integer two-root sieve along the largest remaining prime. If $C_5$ is its cofactor, the two small odd prime factors give

$$
\frac{\mathfrak S(NC_5)}{\mathfrak S(N)}
\le\frac83(1+O_\gamma(N^{-\gamma})).
$$

The factor is $8/3$, not a generic two-root local factor at primes dividing the cofactor. A row sieve with radius $N^{1/16}$ and $C_5\le N^{5/6}$ gives a total CRT error $O(N^{23/24}(\log N)^{11})$. Complementary active divisors and the small-prime harmonic sums yield

$$
Q_{\mathrm{end}}\le C_{J,\gamma}\delta\eta\,P_J/L+o(P_J/L),
$$

with $C_{J,\gamma}$ independent of $\eta$. The original hard-cutoff thin strip is separately lower order.

The correct order is: fix $\eta$; prove middle and endpoint bounds as $N\to\infty$; then take the infimum over these valid bounds as $\eta\downarrow0$. No theorem with a fixed positive-power hypothesis is applied directly to a moving $\eta(N)$ or a fixed prime. Exact rational Taylor lower certificates for the exponential give $\log48<31/8$ and $\log49<39/10$, producing the rational bound above.

## 6. Further payment and the unresolved remainder

The five-prime family $\mathcal F_5$ has two distinct primes in $[N^{.00074},N^{.00076}]$ and three distinct primes greater than $N^{.01}$; all five primes are distinct. Its actual original-kernel absolute cost has paper eventual price $0.008$.

The families $\mathcal F_5,\mathcal F_6$ are disjoint by partner rank. Each lies outside its already paid rough $Q_5$ or $Q_6$ family. Define

$$
R_{\mathrm{rest}}=R-Q(\mathcal F_5)-Q(\mathcal F_6).
$$

Then

$$
R\le R_{\mathrm{rest}}+0.0615P_J/L.
$$

Thus $R_{\mathrm{rest}}\le.0498P_J/L$ suffices for the $.1113$ channel, while $R_{\mathrm{rest}}\le.0544P_J/L$ suffices for the $.1159$ channel. The older narrow six-prime price $.00005$ is included in the whole-family coverage and is not added again. A wider alternative with a different large-prime cutoff likewise replaces overlapping coverage.

There is also an existing paper payment for the actual three-prime complementary strip

$$
\mathcal D_{3,\mathrm{strip}}=
\{m:\ m\text{ is a product of three distinct primes},\quad
m^{.319}\le\min_{p\mid m}p<m^{.32}\},
$$

within the same original partner shell and unit domain. Its composite-source positive cost $D_{3,\mathrm{strip}}$ has paper upper coefficient $.0265$. The estimate applies to this actual strip; it is not obtained by subtracting the prices of two nested families. The strip is outside the already paid $D_{3,.32}$ family, and the five- and six-prime families are disjoint from it by partner rank. Its prime-source negative credit is retained once in the residual.

Here is the direct price mechanism. Put $\beta=.319$ and let $d=1-c_{\mathrm{paper}}=.758843722246\ldots$ be the improved paper upper coefficient for the actual nonnegative composite source. Mark only the unique least partner prime $p$. All single-prime divisors are below $K$ and all pair divisors exceed $K$, so the composite partner kernel is exactly $-\log m$. A variable radius $R_p=N^{1/4-\sigma}/\sqrt p$ keeps $pR_p^2\le N^{1/2-2\sigma}$, while the two remaining partner primes exceed $R_p$. The whole nonnegative source and its actual full-center BV give the direct strip integral

$$
\limsup\frac{L D_{3,\mathrm{strip}}}{P_J}
\le4d\int_{\beta}^{.32}\frac{da}{a(1-2a)}
=4d\log\!\frac{.32(1-2\beta)}{\beta(1-.64)}
=4d\log\!\left(1+\frac{25}{2871}\right)
<\frac{100d}{2871}<.0265.
$$

This price still uses paper analytic input, including the improved composite-source coefficient, in **both** mass channels. The `.0233` channel's internal formal mass theorem does not formalize this separate strip estimate.

For $R_{\mathrm{last}}=R_{\mathrm{rest}}-D_{3,\mathrm{strip}}$, the combined additional price is exactly $.008+.0535+.0265=.088$. Hence the two sufficient targets are

$$
R_{\mathrm{last}}\le.0233P_J/L
\quad\hbox{or}\quad
R_{\mathrm{last}}\le.0279P_J/L,
$$

for the sharpened formal mass and stronger paper mass channels respectively. The conditional Lean wrappers retain the strip price as an explicit asymptotic upper-bound premise. No full estimate of either residual target has been proved.

The whole $R_{\mathrm{rest}}$ estimate remains open. It retains the semiprime bulk $U_2-V_2$, complementary three- and four-prime costs and their genuine negative credits, other five- and six-prime structures, and all unpaid higher partner ranks. The source factor-rank cutoff does not remove higher partner ranks.

Complete rough near-diagonal partner families can be paid as lower-order contributions by their geometric sieve estimates. Across an exponent interval of fixed positive width, however, summing $O(\log N)$ thin strips restores the $P_J/L$ scale. In the nonrough complement the complete small-divisor coefficient has both signs. No sufficiently small joint constant for those remaining signed correlations has been established.

The next mathematical result needed is an upper bound for that exact residual, with its negative credits preserved and all parameter ranges aggregated. A finite identity, a finite numerical check or a large-constant single-box bound does not supply it. Even a successful eventual bound must then be accompanied by coverage of the finite initial interval to prove Goldbach for all even $N\ge4$.
