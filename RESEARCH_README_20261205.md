# Current technical route and conditional Goldbach theorem

Date: **2026-12-05** (Asia/Shanghai).

This note summarizes the formal reduction, the new conditional closure for the actual remainder, and the subsequent research on the remaining reflected correlation. Verified source bridges, conditional assembly and paper analytic estimates have separate scopes. The whole-remainder bound is still open, so this is not an unconditional proof of the binary Goldbach conjecture.

## What condition implies Goldbach?

Fix one admissible proportional interior shell

\[
J_N=(\alpha N,\beta N],\qquad
0<\alpha<\beta<1,\quad \beta\le 2\alpha.
\]

Let \(L=\log N\), \(\mathfrak S(N)\) be the actual Goldbach singular series, \(\mathcal B_J(N)\) the nonnegative wheel budget, and \(\mathcal C_H(N)\) the complete centered reflection core of the actual signed source. These are the repository's arithmetic objects, rather than independently chosen model quantities.

The existing Lean theorem proves the following implication. There is a cutoff threshold; choose a sufficiently large cutoff exponent once, before taking the limit through even targets. At that same fixed cutoff, assume

\[
\boxed{
\mathcal C_H(N)\le\frac15\mathcal B_J(N)
\quad\text{for every sufficiently large even }N.
}
\]

Then, for every sufficiently large even \(N\),

\[
\boxed{
R_{\mathbb P,J}(N)
\ge\frac1{30}\mathfrak S(N)|J_N|>0,
}
\]

and consequently \(N\) is a sum of two primes. A stronger hypothesis \(\mathcal C_H\le\mathcal B_J/30\) gives the stronger lower bound \(R_{\mathbb P,J}\ge\mathfrak S(N)|J_N|/5\).

The implemented terminal theorems are in [WeightedReflectionReduction.lean](lean/GoldbachChowla/Assembly/WeightedReflectionReduction.lean):

- `GoldbachChowla.goldbach_of_one_fifth_weighted_reflection_budget`;
- `GoldbachChowla.goldbach_mass_of_one_thirtieth_weighted_reflection_budget`.

They establish the ordinary source distribution, arithmetic mass and tail inputs internally. The displayed complete-core inequality remains the open arithmetic hypothesis.

The formal conclusion is **eventual Goldbach**. To conclude the conjecture for every even integer at least four, one must also cover the finite initial range below a valid common threshold. This note neither supplies a new effective threshold nor claims that an unspecified finite range has been checked.

## The arithmetic source and the proof interface

The source is the actual signed sequence

\[
F_N(n)=\mathbf1_{J_N}(n)\mathbf1_{(n,N)=1}
\log n\,h(n)\mathbf1_E(n).
\]

It has positive prime terms and nonpositive retained composite terms. The unit projection, factor geometry and square correction are part of its definition. They must survive changes of variables and decompositions.

The published proof route is:

1. Construct the finite source and prove its sign, support and amplitude bounds.
2. Prove ordinary maximal-prefix distribution for this same source, using its finite arithmetic center.
3. Establish the arithmetic mass lower bound and the discrete complementary tail.
4. Assemble the same-cutoff ledger and reduce prime-pair positivity to the one-sided complete-core budget above.

The [baseline scope and verification](README.md) and [release verification](RELEASE_VERIFICATION.md) record the existing Lean coverage. The current research is an attempt to pay additional parts of the remaining core; it does not replace the terminal hypothesis by an unproved density assertion.

## Already published local cost improvement

The separately verified [fractional-marking supplement](supplements/fractional-marking-20261204/README.md) controls a specified three-prime by three-prime arithmetic cost in its native normalization:

\[
C_s(N)\le(\kappa_{64}+\varepsilon)
\frac{\mathfrak S(N)|J_N|}{\log N},\qquad
\kappa_{64}=\frac{199791586544453}{2000000000000000}.
\]

Its 64 Lean modules and separate verification evidence are already published. This is a local cost theorem. It does not by itself bound every remaining partner layer or establish the complete reflected-core inequality.

## The current same-remainder closure

The [new remainder supplement](supplements/remainder-closure-20261205/README.md) makes the existence argument explicit for the original source, fixed cutoff and actual finite center. It defines the remainder using six **actual arithmetic terms**:

$$
\mathcal C_H=R+\operatorname{Paid}_6,\qquad
\operatorname{Paid}_6=D_{3,.32}+D_{4,.22}+Q_5+Q_6+Q_{2,\mathrm{small}}+Q_{2,\mathrm{edge}}.
$$

The composite-source positive costs in $D_3,D_4$ are removed while their prime-source negative credits stay in $R$. Each $Q$ is the complete signed contribution on its own partner family. Its internal negative credit is not available a second time. The center is retained once. This split is not defined by subtracting numerical prices from the core.

The native closure has the following form. If the actual source mass has liminf at least $c$, the six actual payments have normalized limsup at most $a$, and

$$
R(N)\le r\frac{P_J(N)}{\log N}\quad\hbox{eventually through even }N,
\qquad r<c-a,
$$

then the existing ordinary ledger gives eventual prime-pair positivity. Here $P_J=\mathfrak S(N)|J_N|$. All mass, price and ordinary errors are chosen below the fixed positive margin $c-a-r$, and their finite collection of thresholds has a common maximum. The conditional implication does not prove its remainder or analytic payment premises.

The exact paper six-price bound is

$$
a_u=\frac{5421415744659378883}{43312326750000000000}
=0.12517027256355787\ldots.
$$

| Actual arithmetic mass input | Sufficient bound for the same $R$ | Scope |
| --- | ---: | --- |
| $.23650126254228$ | $R\le.1113P_J/\log N$ | Mass bridge formalized; six analytic price inputs and final $R$ bound remain separate |
| $.2411562777535514\ldots$ | $R\le.1159P_J/\log N$ | Stronger paper mass is an additional explicit input; final $R$ bound remains separate |

The margins are respectively $.000030989978722\ldots$ and $.000086005189993\ldots$. Neither route can spend a compulsory fixed $.0001$ ordinary loss. It uses the already available arbitrary fixed precision and therefore an appropriately later eventual threshold. The rounded six-price total $.1254$ cannot support the $.1159$ target.

Further paper estimates cover an actual five-prime family at absolute price $.008$ and the whole two-small-prime six-prime family at $.0535$. The latter has two distinct odd small primes at most $N^{.001}$ and four distinct primes greater than $N^{.01}$, with no fixed positive-power lower endpoint for the small primes. It replaces the earlier narrower $.00005$ coverage. For

$$
R_{\mathrm{rest}}=R-Q(\mathcal F_5)-Q(\mathcal F_6),
$$

the corresponding sufficient targets are $.0498P_J/\log N$ and $.0544P_J/\log N$. These are new **conditions**, not proved full-residual estimates.

An existing paper bound additionally pays the actual three-prime strip with least relative prime exponent in $[.319,.32)$ at positive-cost coefficient $.0265$. Removing this composite-source cost, while retaining its prime-source negative credit, gives sufficient further residual targets $.0233$ and $.0279$ in the respective mass channels. The strip estimate is an input for the literal strip, not the difference of two nested upper bounds. The conditional Lean wrappers expose its asymptotic price premise; the full further residual estimates are unproved.

The [paper-results note](supplements/remainder-closure-20261205/PAPER_RESULTS.md) gives the precise inputs and route: source height $548/5$ and rough-eight support; complete Möbius fibers; even-rank complementary pairing with tent area $ab$; a uniform small-end two-root sieve with local-factor ratio $8/3$; whole-partner BV with the true full center; and final assembly with a small strict positive constant. Complete-fiber identities do not apply to arbitrary selected Vaughan boxes. Source roughness does not imply partner roughness.

## Current research: preserve the signed source and the true coefficients

The remaining semiprime-partner contribution is studied without discarding the source's negative terms. The existing Type I payment and its finite unit centers are retained.

For a prime block \(p\sim P\), the actual Vaughan Type II term has the form

\[
T_P=\frac1L\sum_{p\sim P}\log p
\sum_{d>U_P,\ v>V_P}
\mu(d)b_{V_P}(v)
\frac{F_N(N-pdv)}{\log(dv)},
\qquad
b_V(v)=\sum_{\substack{e\mid v\\e>V}}\Lambda(e).
\]

Here \(d,v\) are integer variables in an exact identity. They must not be given new primality, squarefreeness or mutual-coprimality conditions. The full identity restores the original prime selector.

The [actual Type II bridge supplement](supplements/typeii-defects-20261205/README.md) formalizes the finite identities, original-source support count, signed single-box bound and complete canonical low-product payout described below. The final mixed signed budget remains a separate obligation.

### 1. A genuine Type II low-product region

Expand \(v=ew\) and aggregate the exact coefficient

\[
\beta_P(r)=\sum_{\substack{de=r\\d>U_P,\ e>V_P}}
\mu(d)\Lambda(e),\qquad |\beta_P(r)|\le\log r.
\]

For each prescribed logarithmic precision \(A\), choose a fixed sufficiently large \(B=B(A)\). The subfamily

\[
de\le\frac{\sqrt N}{2P(\log N)^B}
\]

can be paid using the original source BV theorem and the coprime coefficient cancellation, after retaining the actual finite center and all shared-prime corrections. The new Lean bridge proves the corresponding complete canonical low-product payout under explicit fixed-power cutoff and BV-range conditions. Its dyadic family theorem includes the logarithmic block count. The precision chooses the modulus loss before the target and moving cutoffs.

The central block \(p\asymp N^{.46}\), \(d,v\asymp N^{.27}\) remains outside this region. After removing the strip, the exact coefficient is

\[
b_{\mathrm{high}}(d,v)=\sum_{\substack{e\mid v\\e>V_P,\ de>R}}\Lambda(e).
\]

It generally depends on both variables. The supplement proves the finite low/high decomposition and recovery of \(b_{V_P}(v)\) when \(R<dV_P\); it does not replace a partially cut high term by an independent column weight.

### 2. Product structure and a weighted local model

In an independent investigation of exact prime-factor labels, the change \(u=bc\) preserves the true convolution

\[
\rho_{B,C}(u)=\sum_{bc=u}
\mathbf1_{\mathbb P\cap B}(b)\mathbf1_{\mathbb P\cap C}(c).
\]

It restores a long product parameter axis. This does not permit the full-source signed BV theorem to be transferred automatically to a selected negative subsource.

For the whole-source Type II term, a better local center uses the actual sampling weight. On a coarse product interval and small-modulus cell \(C\), take the weighted mean of \(F_N(N-pdv)\) with weight

\[
w_{dv}=\frac{b_{V_P}(v)^2}{\log^2(dv)}.
\]

The weighted mean exactly minimizes the corresponding finite weighted squared error among constants on the same cells. This is an algebraic optimization statement, not a new independence assumption. The model contribution can be separated from the true arithmetic residual. The column-weight analytic application concerns full original boxes or boxes entirely untouched by the paid strip; a partially cut box requires its actual two-variable high coefficient.

### 3. Keep the Cauchy square defect

The exact identity

\[
\left(\sum_i x_i^2\right)\left(\sum_i a_i^2\right)
-\left(\sum_i x_i a_i\right)^2
=\sum_{i<j}(x_i a_j-x_j a_i)^2
\]

retains information discarded by a coarse Cauchy estimate. For

\[
a_{p,d,v}=\frac{b_{V_P}(v)}{\log(dv)}F_N(N-pdv),
\]

the source's rough support controls the nonzero matrix entries. Support-zero pairs give an explicit part of the nonnegative square defect. The actual support-count bridge now proves, on a **single fixed-positive-power integer box with fixed `PMH <= K*N`**, the bound

\[
|T|\ll_{g,\varepsilon,K}\frac{N}{\log N}.
\]

This corrects the earlier, weaker \(N/\sqrt{\log N}\) Frobenius estimate. The implied constant is not the required small budget constant, and the estimate does not automatically pay the sum of every remaining box. The original generic finite theorem still accepts a support estimate for arbitrary finite sets. The new specialized theorem `actualTypeIISupport_uniform_card` proves that estimate for the actual fixed-power integer rectangles; `actualSignedTypeIIBox_uniform_main_scale` assembles the original signed sum. These are actual-source terminals, not an inference from the finite identities alone. Residuals are treated only after separately bounding the model.

### 4. Complete rough-quotient aggregation

For \(q>1\), \(U,V\ge1\), and every prime factor of \(q\) greater than \(\max(U,V)\), the complete finite divisor coefficient satisfies

\[
\sum_{\substack{dv=q\\d>U,\ v>V}}\mu(d)b_V(v)
=\Lambda(q)-\log q.
\]

For a non-prime-power rough quotient, division by \(\log q\) gives `-1`: the corresponding fully aggregated contribution is exactly \(-F_N(N-pq)\). This explains why the remaining saving cannot be attributed to the signs of \(\mu\) alone. The true reflected source and its signed correlations still need control. This complete-divisor identity does not hold for an arbitrary selected dyadic box, and it supplies no joint prime-distribution estimate by itself. Its Lean statement and actual-source bridge are in the finite supplement.

## What remains unproved?

The current obstacle is a sufficiently sharp **one-sided bound for the actual signed remainder**, with all remaining regions aggregated and a controlled small constant. The already paid Type I, complete canonical low-product region and earlier local payments are retained.

In the current same-six-payment ledger, neither $R\le.1113P_J/\log N$ nor $R\le.1159P_J/\log N$ has been proved. After the additional paper five-/six-prime and three-prime-strip coverage, the corresponding $.0498$ / $.0544$ and $.0233$ / $.0279$ residual conditions are also open. The residual contains the open semiprime bulk $U_2-V_2$, the remaining complementary three- and four-prime regions and their negative prime-source credits, other five- and six-prime structures, and unpaid higher partner ranks. A factor-rank cutoff for the source does not remove the partner's higher ranks.

For the Type II route, the far non-diagonal, small-gcd double-source correlation remains part of the hard region. Geometric estimates pay coarse balanced witness families and individual thin strips; summing a fixed positive-width exponent region can restore the $P_J/\log N$ scale. The nonrough complement retains a sign-changing complete small-divisor kernel. Neither observation supplies the required joint small constant.

The older target $0.0733998821$ for $\widetilde A_N/\mathcal B_J(N)$ belongs to a different research ledger. It remains unproved, but it is not a universal current target and cannot be compared numerically with the native $R$ thresholds without identifying the quantities and normalization. The baseline complete-core theorem and the new native-remainder theorem are both conditional on their stated upper estimates.

In particular, none of the following alone proves the missing bound: a positive average over \(N\), positive major arcs, a small local mean, a factorization identity, or an \(O(N/\log N)\) estimate with an uncontrolled constant.

## Verification status on this date

| Material | Status |
| --- | --- |
| Original 430-module reduction | Published build and declaration-audit evidence |
| Fractional-marking supplement | Published separate 64-module verification |
| Actual Type II support, finite identities and canonical low-product bridges | Verified: 23 freshly rebuilt modules; 432 owned declarations, including 368 theorems |
| Original-source support and signed single-box bound; canonical low-product and dyadic payout | Proved in Lean under the stated fixed-power and BV-range geometry |
| Actual-remainder and six-payment closure | Verified conditional interfaces: 13 owning modules; 344 owned declarations, including 280 theorems; 23 dependencies freshly rebuilt |
| Sharp source, rough-eight and finite compression/moment bridges | Included as separate formal modules; their statements do not discharge the full analytic residual estimate |
| Six improved analytic prices, stronger paper source mass, five-prime and whole six-prime asymptotics | Paper inputs; finite rational checks do not establish full analytic Lean coverage |
| Complete reflected-core budget and every displayed whole-remainder target | Open |

The 11 Fractional source dependencies rebuilt for the 23-module Type II audit are a subset of the existing 64 Fractional modules. They are not an additional independent module family. Existing audit counts are not extended to new sources by implication.

GPT and Claude contributed substantially to the mathematical development. Such contributions are distinguished from Lean compilation, axiom auditing and the remaining arithmetic proof obligations.
