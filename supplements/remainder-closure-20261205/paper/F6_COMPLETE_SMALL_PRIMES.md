# A six-prime remainder with two unrestricted small primes

Date: 2026-12-05.

This note proves a paper estimate for one specified family in the **original** reflected kernel. It does not prove the complete reflected-core budget or binary Goldbach. The fixed-prime-product distribution input is stated explicitly below; its use here is a paper specialization, not a claim that the complete analytic specialization has already been implemented in Lean. The accompanying Python programs check finite identities and constants, not PNT, BV, sieve asymptotics, or this analytic theorem.

## 1. Objects and statement

Fix an admissible shell

$$
J_N=(\alpha N,\beta N],\qquad 0<\alpha<\beta<1,\quad \beta\le2\alpha.
$$

Write $L=\log N$, $|J_N|=(\beta-\alpha)N$, and

$$
P_J(N)=\mathfrak S(N)|J_N|,\qquad
\mathfrak S(N)=2C_2\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},
\quad C_2=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right).
$$

Use the repository's actual source $F_N(n)$, including its shell, target-unit projection, source region, and square correction. Its definition is [actualSource](../../../lean/GoldbachChowla/Source/IntegerWeight.lean). The present estimate uses only

$$
|F_N(n)|\le H\log n,\quad H=\frac{548}{5},\qquad
F_N(n)\ne0\Longrightarrow P^-(n)>n^{1/8},
\tag{1.1}
$$

and the stated shell/unit support. It does not use a mean-value formula or ordinary BV for $F_N$, positivity of $F_N$, or GRH.

Choose the same fixed positive cutoff exponent $C_{\mathrm{cut}}$ as in the original ledger, before taking $N$ to infinity, and set

$$
K_N=\left\lceil \sqrt N\,L^{C_{\mathrm{cut}}}\right\rceil,
\qquad
b_K(m)=\mu(m)\sum_{\substack{d\mid m\\d\ge K}}\mu(d)\log d.
\tag{1.2}
$$

For a squarefree composite $m$, the complete divisor identity gives

$$
b_K(m)=-\mu(m)\sum_{\substack{d\mid m\\d<K}}\mu(d)\log d.
\tag{1.3}
$$

These are the original kernel and strict head convention; no new smooth cutoff is introduced.

Fix

$$
\delta=\frac1{1000},\qquad \gamma=\frac1{100}.
$$

Let $\mathcal F_{6,N}$ contain the integers in $N-J_N$ with $(m,N)=1$ and the unique factorization

$$
m=\ell_1\ell_2x_1x_2x_3x_4,
\quad 2<\ell_1<\ell_2\le N^\delta,
\quad N^\gamma<x_1<x_2<x_3<x_4,
\tag{1.4}
$$

where all six factors are distinct primes. There is **no fixed positive-power lower bound** on $\ell_1$ or $\ell_2$. Excluding the prime 2 loses no actual term for even $N$, because of the original unit projection.

Define

$$
Q_{6,\mathrm{abs}}(N)=\frac1L\sum_{m\in\mathcal F_{6,N}}
|F_N(N-m)b_{K_N}(m)|.
$$

**Paper theorem.** With the analytic input package in Section 4, the following estimate holds through even targets:

$$
\limsup_{\substack{N\to\infty\\2\mid N}}
\frac{LQ_{6,\mathrm{abs}}(N)}{P_J(N)}
\le\frac{828182125}{15500125998}
=0.05343067050595984\ldots.
\tag{1.5}
$$

Consequently, for all sufficiently large even $N$,

$$
Q_{6,\mathrm{abs}}(N)\le\frac{107}{2000}\frac{P_J(N)}L
=0.0535\frac{P_J(N)}L.
\tag{1.6}
$$

The inputs in Section 4 are ordinary prime-product PNT/BV and sieve statements, without a new reflected-distribution assumption. Their formal coverage must be assessed separately from this paper theorem. The theorem is not an estimate for every six-prime partner or for the full remainder.

## 2. The hard cutoff, the exact fiber, and its tent

Let $A=\ell_1\ell_2$, $B=x_1x_2x_3x_4$, and define the genuine exceptional set

$$
\mathcal E_K=\{m\in\mathcal F_{6,N}:\exists d\mid m, m/K\le d\le K\}.
\tag{2.1}
$$

All closed endpoints belong to this set. Section 5 pays its absolute contribution, uniformly down to fixed small primes. Outside $\mathcal E_K$, the predicates $d<K$ and $d<\sqrt m$ agree for every divisor of $m$, because $K>\sqrt m$. Thus replacing the head cutoff by $\sqrt m$ is an exact finite step on this regular set.

Put $a_0=\log\ell_1$, $b_0=\log\ell_2$, $k=(\log m)/2$, with $a_0\le b_0$, and

$$
G_A(t)=\sum_{\substack{c\mid A\\ct<\sqrt m}}\mu(c)\log(ct),
\qquad g(T)=G_A(e^T).
$$

Listing the four divisors of $A$ gives, away from the excluded endpoints,

$$
g(T)=
\begin{cases}
0,&T<k-a_0-b_0\ \text{or}\ T>k,\\
-(T+a_0+b_0),&k-a_0-b_0<T<k-b_0,\\
-a_0,&k-b_0<T<k-a_0,\\
T,&k-a_0<T<k.
\end{cases}
\tag{2.2}
$$

For complementary divisors $t,B/t$, their log coordinates satisfy $T+S=2k-a_0-b_0$. On writing

$$
a=\frac{\log\ell_1}{\log m},\quad b=\frac{\log\ell_2}{\log m},
\quad w=\frac{\log t}{\log m},
$$

the exact complementary fiber is

$$
G_A(t)+G_A(B/t)=-2\log m\,T_{ab}(w),
\quad
T_{ab}(w)=\max\{0,\min(a,\tfrac12-w,a+b-(\tfrac12-w))\}.
\tag{2.3}
$$

It lies in $[-2\log\ell_1,0]$; a nonzero value requires

$$
\sqrt m/A<t<\sqrt m.
\tag{2.4}
$$

Since $\mu(m)=1$, the four single/triple complementary pairs of $B$ contribute negatively to $b_K$; its three pair/pair partitions contribute positively. At most one single/triple pair is active. Otherwise two $B$-primes would be at least $\sqrt m/A$, and the two remaining primes exceed $N^\gamma$, implying $N^{2\gamma}\le A\le N^{2\delta}$, a contradiction. Therefore

$$
-2\log\ell_1\le b_K(m)\le6\log\ell_1,
\tag{2.5}
$$

and, retaining the exact weights,

$$
|b_K(m)|\le2\log m\left(
\sum_{1+3\ \mathrm{marks}}T_{ab}(w)+
\sum_{2+2\ \mathrm{marks}}T_{ab}(w)\right).
\tag{2.6}
$$

For $u=1/2-w$, the nonzero pieces of the tent are $u,a,a+b-u$ on $[0,a],[a,b],[b,a+b]$. In particular,

$$
\int_{1/2-a-b}^{1/2}T_{ab}(w)\,dw
=\frac{a^2}{2}+a(b-a)+\frac{a^2}{2}=ab.
\tag{2.7}
$$

The factor $ab$ is essential. Replacing the kernel by its height before integrating loses this cancellation against the two small-prime harmonic axes.

## 3. Ordered prime factors, marked densities, and the mass bound

First fix $\eta>0$ and restrict to $\ell_1>N^\eta$. All logarithmic coordinates now have fixed positive lower bounds. The conversion from the absolute $\log N$ window to relative $\log m$ coordinates is made with fixed positive padding: $m\asymp_JN$ gives $\log m/L=1+O_J(1/L)$. Fix the padding before $N$, then let it decrease after the asymptotic estimates. It is not an equality of the two windows at finite $N$.

For three **unordered** primes whose relative coordinates sum to $s$, the reciprocal simplex density is

$$
K_3(s)=\frac1{3!}\int_{\substack{x,y,z\ge\gamma\\x+y+z=s}}\frac{dx\,dy}{xyz}.
$$

Using $1/(xyz)=(1/s)(1/(xy)+1/(xz)+1/(yz))$ and symmetry yields

$$
K_3(s)=\frac1{2s}\int_{\substack{x,y\ge\gamma\\x+y\le s-\gamma}}\frac{dx\,dy}{xy}
\le\frac1{2s}\log^2\frac{s-2\gamma}{\gamma}.
\tag{3.1}
$$

The density is zero if the simplex is empty. For an unordered pair,

$$
K_2(t)=\frac12\int_\gamma^{t-\gamma}\frac{dx}{x(t-x)}
=\frac1t\log\frac{t-\gamma}{\gamma}.
\tag{3.2}
$$

Let $h=1/2-2\delta$. Every active complementary sum $w,s$ lies in $[h,1/2]$. Set

$$
\Lambda_3=\log\frac{1/2-2\gamma}{\gamma}=\log48,
\qquad
\Lambda_2=\log\frac{1/2-\gamma}{\gamma}=\log49.
$$

A single/triple mark means a specified single prime and three unordered remaining primes, so its density is bounded by $\Lambda_3^2/(2h^2)$. There is no extra factor 4: choosing the single is already part of the marked parameterization. A pair/pair mark means two unordered pairs, with the additional factor $1/2$ for exchanging the pairs. Its density is at most $\Lambda_2^2/(2h^2)$. The three partitions have already been counted; no further factor 3 is permitted.

Multiplying by the actual kernel weight $2T_{ab}$ and using (2.7), these two positive marked masses are at most

$$
\frac{ab\Lambda_3^2}{h^2},\qquad \frac{ab\Lambda_2^2}{h^2}.
$$

The two small primes are uniquely identified by their scale. Their order contributes exactly $da\,db/(ab)$ on $a<b$, not a second $1/6!$. Hence the leading weighted mass of the positive middle envelope satisfies

$$
I_{\mathrm{mid}}(\eta)
\le\frac{\Lambda_3^2+\Lambda_2^2}{h^2}
\int_{\eta<a<b<\delta}da\,db
=\frac{(\Lambda_3^2+\Lambda_2^2)(\delta-\eta)^2}{2h^2}.
\tag{3.3}
$$

All bounds are integrals of positive marked domains. None is obtained by subtracting two upper bounds for nested families.

## 4. The precise paper distribution and sieve inputs

The following is the analytic contract used for the middle. For fixed positive coordinate lower bounds, fixed factor count, fixed affine-log polytope labels and bounded nonnegative piecewise-affine log weights, form the actual prime-product sequence

$$
V_N(m)=\log m\,\mathbf1_{m\in N-J_N}\mathbf1_{(m,N)=1}
\sum_{\substack{\mathbf p\ \mathrm{with\ the\ specified\ labels}\\\prod p_i=m}}
w(\log p_i/\log m).
\tag{4.1}
$$

For the particular two marked six-prime envelopes above, use:

1. **Arithmetic mass.** $\sum_mV_N(m)\le(I+o(1))|J_N|$, with the reciprocal-simplex integral for that same positive envelope.
2. **Ordinary maximal-prefix BV with the literal full center.** For every fixed $A>0$, some fixed $B_A$ gives, for $Q\le\sqrt N/L^{B_A}$,

   $$
   \sum_{\substack{q\le Q\$q,N)=1}}
   \max_{(c,q)=1}\max_{Y\le N}
   \left|\sum_{\substack{m\le Y\\m\equiv c\pmod q}}V_N(m)
   -\frac1{\varphi(q)}\sum_{m\le Y}V_N(m)\right|
   \ll_A N/L^A.
   \tag{4.2}
   $$

   Its fixed-divisor-weighted version is obtained by the existing Cauchy/divisor-moment argument and a stronger requested log precision.
3. **Full-center conversion.** If the rectangle proof first supplies a center restricted by $(m,q)=1$, the omitted mass is paid before using (4.2). Since every factor has a fixed positive-power lower bound, its total correction is $O(N^{1-c_\eta}L^B)$, for some fixed $c_\eta>0$. It need not be uniform as $\eta\downarrow0$.
4. **One-dimensional sieve.** For $g_N(p)=0$ when $p\mid N$ and $g_N(p)=1/(p-1)$ otherwise, the attained Selberg denominator satisfies $1/G_N(R)=(1+o(1))\mathfrak S(N)/\log R$, uniformly at fixed positive-power levels. The same minimizing weights have a fixed divisor-power bound.
5. **Integer two-form sieve.** For an interval in $r$, root counts for $r(N-cr)$, the corresponding attained denominator, and CRT give the interval length divided by the denominator plus $O(R^2L^{10})$. Its local form at primes dividing $c$ is retained in Section 5.

These statements are paper inputs/specializations of the project's prime-axis, grouped-prime-axis and sieve machinery. Existing finite/rectangular components include [prime-product energy bounds](../../../lean/GoldbachChowla/Analytic/SourcePrimeProducts.lean), [prime-product bilinear bounds](../../../lean/GoldbachChowla/Analytic/SourceBilinearPrimeProducts.lean), [maximal-prefix character reduction](../../../lean/GoldbachChowla/Analytic/SourcePrimeProductPrefixDiscrepancy.lean), and the [uniform two-root denominator](../../fractional-marking-20261204/lean/Fractional/UniformDenominator.lean). These links do **not** assert that (4.1)--(4.2), with the present tent and all labels, is already a single proved Lean terminal.

The paper specialization groups five true prime axes into a divisor-bounded coefficient and leaves a true prime axis for Siegel--Walfisz; finite product multiplicity is at most $6!$. A common half-open log grid, ordinary prefix differences for $N-J_N$, positive boundary envelopes, and finite Abel summation handle sorting, affine faces and the tent weight. Fixed positive-power coordinates supply geometric room in the rectangular BV estimate. This is a fixed-polytope argument, not an assertion that arbitrary masks inherit BV. Collisions and equality faces are covered by positive padded neighborhoods or fixed-power error bounds.

For the middle, take $\rho=1/8-10^{-6}$ and $R_0=\lfloor N^\rho\rfloor$. By (1.1), an actual nonzero source point passes the $R_0$-rough sieve. Since $|F_N|/L\le H$, (2.6) bounds the regular cost by

$$
H\sum_mV_N(m)\mathbf1_{P^-(N-m)>R_0}.
$$

Apply the positive sieve to $V_N$. The local density above is used **after** the full-center conversion. Partner primes can coincide with sieve primes; no tuple-wise coprimality is assumed. The expanded moduli are at most $R_0^2=N^{1/4-2\cdot10^{-6}}$, inside the ordinary BV range with a fixed power margin. Therefore, after fixing the padding and then letting it decrease,

$$
\limsup\frac{LQ_{\mathrm{mid}}(N;\eta)}{P_J(N)}
\le\frac H\rho
\frac{(\Lambda_3^2+\Lambda_2^2)(\delta-\eta)^2}{2h^2}.
\tag{4.3}
$$

This includes the thin part paid next.

## 5. A uniform small-end estimate for the complete hard kernel

Let $Q_{\mathrm{end}}(N;\eta)$ denote the same absolute cost with $\ell_1\le N^\eta$, for $0<\eta\le\delta$. This section proves

$$
Q_{\mathrm{end}}(N;\eta)
\le 53870592000\,B_J\,\delta\eta\,\frac{P_J(N)}L
+o_{J,\delta,\gamma}(P_J(N)/L),
\tag{5.1}
$$

where the constant and an upper bound for the error are uniform in $\eta$.

### 5.1 Actual rows and all local factors

Choose the largest $B$-prime $r$ as the free integer, and write the five-factor cofactor as $C_5=\ell_1\ell_2xyz$. Then $C_5\le N^{5/6}$ and $r\ge m^{1/6}$. Put $R=\lfloor N^{1/16}\rfloor$. Both the prime $r$ and an actual nonzero source $N-C_5r$ pass this sieve for large $N$.

If $(C_5,N)>1$, the original unit condition makes the whole actual row zero. Otherwise the two forms $r$ and $N-C_5r$ have

$$
\nu(p)=\begin{cases}1,&p\mid NC_5,\\2,&p\nmid NC_5.\end{cases}
\tag{5.2}
$$

In particular, if a small prime divides $C_5$, the second form is the nonzero constant $N$ modulo that prime; there is only the root $r=0$. Prime 2 has one root because $N$ is even. No requirement that the cofactor primes exceed the sieve limit is used.

The denominator with these root counts is $G_{NC_5}(R)$. Here $NC_5$ is only its root-count index: the actual target and source remain $N$. The existing uniform denominator theorem applies since $N\le NC_5\le N^{11/6}$ and eventually

$$
\frac1{32}\log(NC_5)\le\log\lfloor N^{1/16}\rfloor.
$$

It gives $G_{NC_5}(R)=(1+o(1))(\log R)^2/(2\mathfrak S(NC_5))$, uniformly in all such cofactors. Also

$$
\frac{\mathfrak S(NC_5)}{\mathfrak S(N)}
=\prod_{p\mid C_5}\frac{p-1}{p-2}
\le\frac83(1+O_\gamma(N^{-\gamma})).
\tag{5.3}
$$

The two distinct odd small primes are worst at 3 and 5; the three remaining factors exceed $N^\gamma$. Thus an eventual safe row bound is

$$
\#\{\text{actual }r\}
\le\frac{8\mathfrak S(N)|J_N|}{C_5(1/16)^2L^2}+O(R^2L^{10}).
\tag{5.4}
$$

The asymptotic coefficient is $2(8/3)=16/3<8$. The interval-endpoint loss is included in the error. There are at most $N^{5/6}$ actual cofactor integers, with unique factorization by the two disjoint scales. Consequently all CRT errors, after source/kernel weights, are

$$
O(N^{5/6+1/8}L^{11})=O(N^{23/24}L^{11})=o(P_J/L).
\tag{5.5}
$$

### 5.2 The full hard-cutoff thin part

For $m\in\mathcal E_K$, complement a thin divisor if necessary so it does not contain $r$. Some nonempty $D\mid C_5$ then satisfies $c_JN/K\le D\le K$, where $c_J=1-\beta>0$. It cannot consist only of $\ell_1,\ell_2$, since their product is at most $N^{.002}$. Mark a $B$-prime in $D$. After fixing the other factors its interval has endpoint ratio at most $K^2/(c_JN)=L^{O(1)}$, and its reciprocal prime sum is $O(\log L/L)$.

The other two large-prime axes have bounded reciprocal mass. Each of the two small-prime axes, now allowed to start at 3, has reciprocal mass $O(\log L)$. There are finitely many subset choices. Hence

$$
\sum_{\text{thin cofactors}}\frac1{C_5}=O((\log L)^3/L).
$$

Using (5.4), the finite bound $|b_K(m)|\le64L$, and (1.1), the whole thin contribution is

$$
O\big(P_J(\log L)^3/L^2\big)+O(N^{23/24}L^{11})=o(P_J/L).
\tag{5.6}
$$

This proof covers fixed small primes and every strict-cutoff endpoint. It does not transfer a fixed-positive-power thin lemma to prime 3 without proof.

### 5.3 The active regular window and the discrete small-prime sum

For a regular nonzero kernel, complement an active $B$-divisor from (2.4) so it does not contain $r$. It cannot be a single nonmaximal $B$-prime, by the same two-large-primes contradiction used for (2.5). It is therefore one of $xy,xz,yz,xyz$, and

$$
\sqrt{c_JN}/A\le D\le\sqrt N.
\tag{5.7}
$$

Define the shell-dependent integer

$$
B_J=1+\left\lceil\frac{\log(1/c_J)}{2\log15}\right\rceil.
$$

Since $A\ge15$, the log of the endpoint ratio in (5.7) is at most $B_J\log A$. Mark one large prime in the chosen subset and fix the other two. It is at least $N^\gamma$, so uniform prime Mertens/PNT and partial summation give the eventual bound

$$
\sum_{\text{marked prime}}\frac1p\le\frac{2B_J\log A}{\gamma L}.
$$

The error is absorbed uniformly because $\log A\ge\log15$. Each remaining large-prime axis has reciprocal mass less than 5 for $\gamma=.01$. Removing ordering only enlarges the positive envelope. Summing the four possible subsets gives

$$
\sum_{\text{eligible }x,y,z}\frac1{xyz}
\le\frac{200B_J}{\gamma}\frac{\log A}{L}.
\tag{5.8}
$$

Finally, the completely discrete estimate

$$
\begin{aligned}
\sum_{\substack{\ell_1\le N^\eta\\\ell_1<\ell_2\le N^\delta}}
\frac{\log\ell_1\log(\ell_1\ell_2)}{\ell_1\ell_2}
&\le2\left(\sum_{p\le N^\eta}\frac{\log p}{p}\right)
       \left(\sum_{p\le N^\delta}\frac{\log p}{p}\right)\\
&\le2\delta\eta L^2+O(\delta L+1)
\end{aligned}
\tag{5.9}
$$

is uniform for $0<\eta\le\delta$. It follows from $\log(\ell_1\ell_2)\le2\log\ell_2$ and $\sum_{p\le X}\log p/p=\log X+O(1)$; if the lower endpoint admits no prime the actual sum is zero. There is no factor $1/\eta$ or $\log(1/\eta)$.

Combining $|b_K|\le6\log\ell_1$, (5.4), (5.8) and (5.9), the coefficient is

$$
\frac{19200H}{\gamma(1/16)^2}=53870592000.
$$

Together with (5.5)--(5.6), this proves (5.1), including the complete hard kernel. The active window's factor $\log A/L$ is what removes the small-end harmonic divergence.

## 6. Limit order and the exact final constant

For every fixed $0<\eta<\delta$, split the same full positive absolute cost into middle and endpoint parts. From (4.3) and (5.1),

$$
\limsup\frac{LQ_{6,\mathrm{abs}}}{P_J}
\le\frac H\rho\frac{(\log^248+\log^249)(\delta-\eta)^2}{2h^2}
+53870592000B_J\delta\eta.
$$

The left side is independent of $\eta$. Take the infimum of these already proved fixed-parameter bounds as $\eta\downarrow0$. No BV theorem is used with $\eta=\eta(N)$. This yields

$$
\limsup\frac{LQ_{6,\mathrm{abs}}}{P_J}
\le\frac H\rho\frac{(\log^248+\log^249)\delta^2}{2h^2}.
\tag{6.1}
$$

Finite positive Taylor polynomials certify $e^{31/8}>48$ and $e^{39/10}>49$. Thus

$$
\log48<31/8,\quad\log49<39/10,\quad
(31/8)^2+(39/10)^2=48361/1600.
$$

Substitute $H=548/5$, $\rho=124999/1000000$, $\delta=1/1000$, and $h=249/500$. The rational upper bound in (6.1) is

$$
\frac{828182125}{15500125998},\qquad
\frac{107}{2000}-\frac{828182125}{15500125998}
=\frac{1074615893}{15500125998000}>0.
$$

This fixed margin absorbs all paper asymptotic errors and proves (1.6). Alternatively fix $\eta_0=1/(10^{13}B_J)$: the endpoint charge is $0.0000053870592$, and its sum with the rational middle bound is still less than $0.0535$.

## 7. Scope, budget, and finite checks

This family lies outside the previously paid six-prime region $\min p\ge m^{2/15}$. It contains the earlier double-small-window six-prime family, so the full-family price **replaces**, rather than adds to, that narrow price. It is disjoint from the five-prime family by actual factor count.

The [six-payment ledger](SIX_PAYMENT_ESTIMATES.md) explains the separate, conditional budget row. The stronger [actual source-mass paper proof](SHARP_SOURCE_MASS.md) and unrounded six-price inputs support the still-unproved target $R\le.1159P_J/L$. After moving the actual five-prime term with price $.008$ and this actual term with price $.0535$, the still-unproved sufficient target is $R_{\mathrm{rest}}\le.0544P_J/L$. Neither inequality is proved here; this is budget consumption and a larger paid support. [R_COVERAGE_AND_GAPS](R_COVERAGE_AND_GAPS.md) identifies the exact remaining partner blocks and the additional already available strip estimate.

The portable programs in [certificates](../certificates/) use only Python's standard library:

- `root_verify_exact_tent.py`: finite tent areas, strict-head/tent examples, Taylor lower bounds, rational price and conditional budget arithmetic;
- `verify_f6_full_small_end.py`: representative local root counts, local-factor and exponent arithmetic, endpoint coefficient and the final assembly constants;
- `verify_f6_small_prime_envelope.py`: exact narrow-family kernel examples and constants, retained for provenance.
- `verify_sharp_source_mass.py`: the separate source-mass note's positive integral enclosures and rational assembly; it does not prove the analytic mass transfer.

Finite examples do not prove the universal finite identities; those follow from the divisor case analysis above. None of these programs proves an analytic input or runs Lean. Formal declarations, their complete types and remaining hypotheses must be reported separately by the release verification.
