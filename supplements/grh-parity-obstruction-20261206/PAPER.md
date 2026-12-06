# One-variable square-root data and an obstruction for binary Goldbach

**Research note, 2026-12-06 (Asia/Shanghai)**

## Abstract

For a prescribed even target and a prescribed polynomial-size family of bounded linear observations, we construct a nonnegative thinning and doubling of the prime weight. The same weight appears on both sides of the additive convolution. It preserves all prescribed one-variable observations to \(O(\sqrt N\log N)\) and has zero convolution at the target. One infinite weight gives infinitely many such targets and, under the classical GRH exceptional-set estimate, has isolated zeros in the quantitative sense below. Lean checks the finite discrepancy theorem, its arithmetic reflection and the simultaneous vanishing at separated targets.

## 1. Finite observation theorem

Let \(N=2m\), \(b:\{0,\ldots,N\}\to\mathbb R_{\ge0}\), and let \(f_1,\ldots,f_M:\{0,\ldots,N\}\to[-1,1]\) be fixed before choosing the model. Take \(V>0\) with \(V\ge 2\sum_{n=0}^{N}b(n)^2\). For \(M\ge1\), there is one weight \(w(n)\in\{0,2b(n)\}\) satisfying

\[
w(n)w(N-n)=0\qquad(0\le n\le N)
\]
and
\[
\left|\sum_{n=0}^{N}(w(n)-b(n))f_j(n)\right|
<\sqrt{2V\log(4M)}+b(m)\qquad(1\le j\le M).
\]

Orient each pair \(\{i,N-i\}\), \(i<m\), independently and put \(w(m)=0\). For observation \(j\), the error is \(\sum_{i<m}\varepsilon_i a_{ji}-b(m)f_j(m)\), where \(a_{ji}=b(i)f_j(i)-b(N-i)f_j(N-i)\) and \(\sum_i a_{ji}^2\le V\). For \(t>0\),
\[
\mathbb E e^{t\sum_i\varepsilon_i a_{ji}}
=\prod_i\cosh(ta_{ji})\le e^{t^2 V/2}.
\]
At \(\delta=\sqrt{2V\log(4M)}\), a union bound for both signs of all observations gives bad-event probability at most \(2M e^{-\delta^2/(2V)}=1/2\). The midpoint costs at most \(b(m)\). The Lean proof selects signs by a nonincreasing conditional exponential potential using the same \(\cosh\) inequality, entirely in finite sums.

For \(b=\theta\), where \(\theta(n)=\mathbf1_{\mathbb P}(n)\log n\), Chebyshev's estimate gives \(\sum b(n)^2\ll N\log N\). With \(M\le N^K\) the discrepancy is \(O_K(\sqrt N\log N)\). A complex test contributes its two real coordinates. For \(D=\lfloor N^{1/2}\rfloor\), one has \(\sum_{d\le D}d=O(N)\) possible residue-class tests and \(\sum_{d\le D}\varphi(d)=O(N)\) character tests for one interval. There are \(O(N^2)\) integer-endpoint intervals. More generally \(D\le N^k\) gives \(O(N^{2+2k})\) tests with these intervals and moduli. Polynomially many additional predetermined bounded tests change only the discrepancy constant. Prime powers contribute \(O(\sqrt N)\) to the difference from \(\Lambda\) against bounded tests, by summing Chebyshev's estimate on \(p\le N^{1/j}\). In particular \(w\le2\Lambda\) and \(w\) is supported on true primes.

The observation family precedes the construction. A family that is adaptive to \(w\), or a claim that the weighted model itself has an Euler product with a specified zero set, lies outside this theorem. Conditional on GRH, the model inherits the numerical one-variable estimates for the prescribed observations from the true prime weight.

## 2. One common weight at separated targets

Put \(N_0=1\) and \(N_j=2^{3^j}\) for \(j\ge1\). In each block \((N_{j-1},N_j]\), orient pairs summing to \(N_j\) whose endpoints both lie in the block. Set the midpoint and the unmatched top segment to zero. Set the finitely many initial values to zero. All pair directions are mutually independent. If a pair summing to \(N_j\) has one endpoint in an earlier block, its other endpoint is in the unmatched top segment. Two earlier endpoints cannot sum to \(N_j\). This gives one weight satisfying \((w*w)(N_j)=0\) for every \(j\).

**Crossing block boundaries.** For an observation supported in \([1,Y]\), include all independent bits from pairs meeting \([1,Y]\) and extend the observation by zero outside that interval. A bit whose other endpoint exceeds \(Y\) still contributes one centered term. The same coefficient-square bound \(2\sum_{n\le Y}\theta(n)^2\ll Y\log Y\) applies to the entire random error. The bound does not use the length of an unfinished block. The deterministic deleted endpoints in \([1,Y]\) number \(O(Y^{1/3}+\log Y)\). A top segment has length at most \(N_{j-1}+1\), starts at \(N_j-N_{j-1}\asymp N_j\), and \(N_{j-1}=N_j^{1/3}\) for \(j\ge2\). Earlier top lengths sum to a constant times the largest. Thus their total weight is \(O((Y^{1/3}+\log Y)\log Y)\). At dyadic horizons \(Y=2^t\), choose the discrepancy constant so the probabilities of exceeding it are summable. Borel–Cantelli gives a realization with the claimed errors for every sufficiently large horizon. A countable intersection handles every fixed modulus exponent. Passing to the next dyadic horizon changes the bound only by a constant.

## 3. Neighboring targets and propagation

Write \(\mathscr R(M)=\sum_{n+n'=M}\theta(n)\theta(n')\), with ordered pairs. For \(M\notin\{N_j\}\), an eligible unordered pair of distinct endpoints depends on two different orientation bits, so its expected model weight equals its true weight. Dropping pairs with a deterministic deleted endpoint costs \(O((M^{1/3}+\log M)\log^2 M)\); the midpoint costs \(O(\log^2 M)\). At fixed \(M\), each orientation bit controls two vertices and can affect at most two unordered pairs. There are \(O(M)\) relevant bits and changing one changes the count by \(O(\log^2 M)\). The bounded-differences inequality gives
\[
\Pr\bigl(|(w*w)(M)-\mathbb E(w*w)(M)|>M/\log M\bigr)
\ll \exp(-cM/\log^6 M).
\]
These probabilities are summable. On a common realization that also satisfies §2, \((w*w)(M)=\mathscr R(M)+o(M)\) for all sufficiently large nonprescribed \(M\).

Conditional on Dirichlet GRH, the classical Hardy–Littlewood argument bounds by \(O_\varepsilon(X^{1/2+\varepsilon})\) the even targets up to \(X\) with \(\Lambda\)-convolution below \(\mathfrak S(M)M/2\). Prime powers cost \(O(\sqrt M\log^3 M)\). Since \(\mathfrak S(M)\) is bounded below on even integers, the model window \((N_j,N_j+N_j^{3/4}]\) contains at most \(O_\varepsilon(N_j^{1/2+\varepsilon})\) even targets with \((w*w)(M)<\mathfrak S(M)M/4\). There is no second prescribed zero in this window for large \(j\). Thus this model fails a proposed propagation law that a zero forces \(N^{5/8}\) such deficits, while satisfying the stated marginal estimates and the nearby exceptional-set bound.

## 4. Screening and the earlier arithmetic inputs

N7 must specify the observations and envelope before selecting a model. The theorem uses one weight on both ends, bounded by \(2\Lambda\). Keeping a partner equal to the true prime weight and imposing \(w\le\theta\) is a different model. In that model, deleting all genuine representations requires deleting at least their entire source-weighted mass. An implication using a prescribed nonlinear reading or the exact identity \(w=\theta\) also needs a separate test.

The earlier parity ledger uses true factor labels and reads \(R=(A-L_\lambda)/2-T_3\). The combined inequality \(L_\lambda\le A-2T_3-\varepsilon U\) is exactly \(R\ge\varepsilon U/2\). A strict zero-margin version is exactly \(R>0\). In its high-conductor expansion, prime moduli \(q\in N-J\) are the explicit \(-2R\) layer plus a computable one-variable term, since \(q\mid N-p\in N-J\) forces \(q=N-p\).

In general, an expansion \(H=aR+b+E\) with \(a>0\) turns a lower bound \(H\ge t\) into \(R\ge(t-b-E)/a\). The coefficient \(a\) measures the sensitivity to the target count. Compare the resulting tolerance on \(R\) with the intended existence threshold before interpreting an affine change of variables as an input. The earlier variance gate has an analogous exact test: if \(V=(G-R)^2/B+W\) with \(B>0\), then \(V<G^2/B\) is equivalent to \(BW<R(2G-R)\). Within-group centering makes \(W\) invariant under a common shift of all row densities. Restoring the common level as part of \(V\) restores this explicit dependence on \(R\).

The finite model does not refute either separate proposed estimate in that ledger with the original factor labels. When a true prime partner is deleted by orientation, its integer point still has \(\Omega=1\). Reading modeled prime support in place of true factor labels requires an additional term. Even in a model that preserves the ledger and the mass bound, zero representations refute the two estimates jointly, whereas either one can still hold separately.

For the three-factor upper bound in the \(N^{11/50}\) rough shell, ordinary source density is \(I_3=0.2834059081\ldots\). The standard linear upper sieve at level \(N^\vartheta\) uses \(2/\vartheta\), giving \(4I_3\) at level \(1/2\). The proposed \(0.39\) is below \(2I_3\). The classical doubled-parity model obstructs a cap below twice the reference when it is admissible for the precise data of that bound. It does not assert that the real three-factor sequence has mass \(2I_3U\), or that this orientation model doubles the retained factor layer.

| Earlier candidate family | Status in this research route |
| --- | --- |
| Weighted Chowla, signed bilinear gates, Y-window and trial-window margins | Conditional reductions, with the target correlation retained in the signed remainder. |
| High-conductor and parity-weighted character-family gates | Fourier or character descriptions of the obstruction. The target layer persists under exact expansion. |
| Local two-factor and five-factor estimates and distribution improvements | Technical inputs in their proved ranges. They do not resolve the prescribed target. |
| Cubic kernel and grouped covariance | The tested zero model sits on the cubic boundary. The covariance gate satisfies the exact variance back-substitution above. |
| Exceptional-character variants | Archive under the Dirichlet GRH premise. They address a different branch. |
| Three-factor and Liouville ledger, candidate 14 | Useful identity and independent upper-bound subproblem. Its exact combined margin is a lower bound on the target count. |

| Rule | Test |
| --- | --- |
| N1 | Give a sufficient implication at the same target, with uniform errors and a stated acceptance scale. |
| N2 | Expand the input and check for an equivalent inequality on the target layer. |
| N3 | Specify the joint information beyond the chosen one-variable tests. |
| N4 | Identify the critical short-quotient or rough-factor range. |
| N5 | Require validity at every sufficiently large target. A cross-target implication must start at each prescribed target. |
| N6 | Put the main term, error and positive margin on the same scale. |
| N7 | Fix the model and observations before using a counterexample. Here the admissible weight is common to both endpoints. |
| N8 | Test invariance under a common change of level, accounting for any fixed absolute anchor. |
| N9 | Test upper bounds too. An admissible doubled-class model rules out a cap below its mass from the retained inputs. |

## 5. Prior work and formal scope

The doubled-parity model is classical. Polymath8b §8 gives a parity obstruction under strong distribution hypotheses for prime-gap sieves in a different input class. The sign estimate here is an elementary discrepancy argument. Granville also uses random thinning of genuine primes for thin Goldbach bases, with a different objective. These are precedents. The literature check did not establish a priority claim for the reflected quantitative formulation or its block variant.

Lean checks the finite discrepancy and reflection, the zero-block theorem for an unbounded system of separated even targets, and the exact margin tests. The Chebyshev specialization, the infinite probabilistic accuracy and the neighboring-target estimate are proved at the paper level.

- [D. H. J. Polymath, *Variants of the Selberg sieve*, §8](https://arxiv.org/abs/1407.4897).
- [J. Spencer, *Ten Lectures on the Probabilistic Method*, chapter 5](https://epubs.siam.org/doi/abs/10.1137/1.9781611970074.ch5).
- [A. Granville, *Refinements of Goldbach's conjecture, and the generalized Riemann hypothesis*](https://dms.umontreal.ca/~andrew/PDF/GoldbachFinal.pdf).
- [G. H. Hardy and J. E. Littlewood, *Some problems of “Partitio Numerorum”; V*](https://doi.org/10.1112/plms/s2-22.1.46).
- [G. Bhowmik and L. Grimmelt, *The exceptional set of the Goldbach problem*, §3](https://arxiv.org/html/2607.27282v1#S3), for the weighted low-count version.
