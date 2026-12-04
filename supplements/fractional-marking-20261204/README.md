# Fractional marking: technical research note

**Date: 2026-12-04**

This supplement proves a local upper bound for an explicit integer cost in the weighted reflected-correlation project. The development connects a new fractional marking weight to the actual arithmetic sieve and an exact rational integral certificate.

## Starting object: the literal ordered triple cost

Fix a `Shell s`, write $J_N$ for its interval, $L=\log N$, and $P_J=\operatorname{mainScale}(s,N)=\mathfrak S(N)|J_N|$. Let $A_{s,N}$ contain the integers $n\in J_N$ with $\gcd(n,N)=1$ such that both $n$ and $N-n$ are products of three distinct primes, every prime factor of a summand $t$ being at least $t^{8/25}$.

$$
C_s(N)=\frac{2}{L}\sum_{n\in A_{s,N}}\log n\,\log(N-n).
$$

The sum is ordered and has no extra $1/2$; only $n$ must lie in the chosen shell. The threshold is each summand's own $t^{8/25}$, which is retained throughout the arithmetic argument. All asymptotic statements below take $N$ through even integers with the shell fixed.

Lean: [ActualCost.lean](lean/Fractional/ActualCost.lean).

## Technical route

### 1. Continuous hinge fractional marking

With $\alpha=8/25$ and $\lambda=1039/3000$, use

$$
w(x)=\frac{(\lambda-x)_+}{3\lambda-1},
\qquad
x_1+x_2+x_3\le1\ \Longrightarrow\ \sum_{i=1}^3w(x_i)\ge1.
$$

The logarithmic coordinates of each actual prime triple satisfy the displayed sum condition, even when their sum is below one. Multiplying the two covers majorizes the positive cost by a weighted count of actual ordered prime-pair fibers.

Lean: [Marking.lean](lean/Fractional/Marking.lean), [ActualMarking.lean](lean/Fractional/ActualMarking.lean), [ActualFibers.lean](lean/Fractional/ActualFibers.lean).

### 2. Bézout parameters retain both cofactor blocks

For marked primes $p,u$, the actual nonempty fiber has $p\ne u$, and Bézout parameters give

$$
pA+uB=N,\qquad n=p(A+ut),\qquad N-n=u(B-pt).
$$

The map from actual $n$ to the integer parameter $t$ is injective, and its shell interval has length at most $|J_N|/(pu)+1$. The sieve acts on the full product $(A+ut)(B-pt)$, retaining both cofactor blocks; its indexed formulation also preserves repeated values of that product.

Lean: [ActualAffineParameters.lean](lean/Fractional/ActualAffineParameters.lean), [IndexedSieve.lean](lean/Fractional/IndexedSieve.lean), [ActualSieveFiber.lean](lean/Fractional/ActualSieveFiber.lean).

### 3. An attained Selberg minimum, the same weights, and CRT error

For even $N$, an integer level $R\ge1$, and squarefree $d$, put $\nu_N(d)=\rho_N(d)/d$, with $\rho_N(\ell)=1$ if $\ell\mid N$ and $2$ otherwise. Writing $\mathcal P(R)=\prod_{\ell\le R,\ \ell\ {\rm prime}}\ell$, define

$$
G_N(R)=\sum_{\substack{d\le R\\d\ {\rm squarefree}}}
 \prod_{\ell\mid d}\frac{\nu_N(\ell)}{1-\nu_N(\ell)}.
\qquad
\min_{\substack{\xi_1=1\\\xi_d=0\ (d>R)}}
 \sum_{d,e\mid\mathcal P(R)}\xi_d\xi_e\,\nu_N([d,e])=\frac1{G_N(R)}.
$$

The finite divisor-lattice inverse constructs an attaining weight supported on $d\le R$, and those same coefficients satisfy $|\xi_d|\le3^{\omega(d)}$. At admissible levels $R<p,u$, CRT proves the multiplicative root density for the actual affine product, while interval residue counts and $\sum_{d\le R,\ {\rm squarefree}}6^{\omega(d)}\le R(1+\log R)^5$ give the explicit remainder $E(R)\le R^2(1+\log R)^{10}$.

Lean: [SelbergOptimal.lean](lean/Fractional/SelbergOptimal.lean), [SelbergWeightBound.lean](lean/Fractional/SelbergWeightBound.lean), [AffineRootProduct.lean](lean/Fractional/AffineRootProduct.lean), [SelbergError.lean](lean/Fractional/SelbergError.lean).

### 4. Correction convolution and uniform absolute moments

The actual denominator is expanded against the divisor kernel $\tau(m)/m$:

$$
G_N(R)=\sum_{d\le R}c_N(d)\sum_{m\le R/d}\frac{\tau(m)}m,
\qquad \sum_{d\ge1}c_N(d)=\mathfrak S(N)^{-1}.
$$

Its absolute moments satisfy uniform bounds
$M_0(N)=\sum_d|c_N(d)|\ll(\log\log N)^2$ and
$M_1(N)=\sum_d|c_N(d)|\log d\ll(\log\log N)^3$.
They control the literal convolution error by
$(2\log R+1)M_0(N)+\log R\,M_1(N)$, yielding
$2\mathfrak S(N)G_N(R)/(\log R)^2=1+o(1)$ uniformly whenever $\log R\ge\delta\log N$ for fixed $\delta>0$, without introducing a target-dependent smoothing exponent $\varepsilon_N$.

Lean: [UniformSieve.lean](lean/Fractional/UniformSieve.lean), [MomentCompletion.lean](lean/Fractional/MomentCompletion.lean), [CorrectionMomentBounds.lean](lean/Fractional/CorrectionMomentBounds.lean), [UniformDenominator.lean](lean/Fractional/UniformDenominator.lean).

### 5. A real floor schedule gives the physical fiber estimate

For $H=N/(pu)$, choose the actual integer level

$$
R=\left\lfloor\frac{\sqrt H}{L^8}\right\rfloor,
\qquad
T_s(N;p,u)\le
\frac{(8+\varepsilon)\mathfrak S(N)|J_N|}{pu(\log H)^2}
+\frac{2048H}{L^6}.
$$

The floor bounds, logarithmic range, and requirement that $R$ remain below the actual roughness thresholds are proved for the relevant fibers. The main coefficient $8$ comes from $1/G_N(R)\sim2\mathfrak S(N)/(\log R)^2$ and $\log R\sim\frac12\log H$, while the displayed error includes the interval-endpoint loss.

Lean: [SieveLevelSchedule.lean](lean/Fractional/SieveLevelSchedule.lean), [SieveLevelRough.lean](lean/Fractional/SieveLevelRough.lean), [ActualFiberAnalytic.lean](lean/Fractional/ActualFiberAnalytic.lean).

### 6. Genuine prime-logarithmic boxes and the moving lower endpoint

For every fixed $0<a<b$,

$$
\sum_{N^a<p\le N^b}\frac{\log p}{pL}\longrightarrow b-a.
$$

The actual roughness condition gives a lower coordinate
$\alpha+\alpha\log\eta/L$, where $\eta>0$ depends only on the fixed shell, rather than the pointwise lower bound $\alpha$. The proof first fixes $a<\alpha$, applies the genuine prime-box limit and exact finite reindexing, and then lets $a\uparrow\alpha$ by continuity of the integral endpoints.

Lean: [ActualOuterSupport.lean](lean/Fractional/ActualOuterSupport.lean), [ActualPrimeBox.lean](lean/Fractional/ActualPrimeBox.lean), [PrimeQuadratureLimit.lean](lean/Fractional/PrimeQuadratureLimit.lean), [PrimeEndpoint.lean](lean/Fractional/PrimeEndpoint.lean).

### 7. Separately convex kernel, integrated chords, and exact ceilings

The limiting cost is bounded by

$$
K=16\int_\alpha^\lambda\int_\alpha^\lambda
 \frac{w(x)w(y)}{xy(1-x-y)^2}\,dy\,dx
\le\frac{199791586544453}{2000000000000000}.
$$

The kernel $1/[xy(1-x-y)^2]$ is separately convex, so its bilinear cell chords give an upper bound that can be integrated exactly against the nonnegative affine weights. The 64-by-64 partition has 4096 cells; each cell receives one upward rational ceiling, and Lean recomputes the charges and total while also proving their connection to the actual double integral.

Lean: [Kernel.lean](lean/Fractional/Kernel.lean), [ChordIntegral.lean](lean/Fractional/ChordIntegral.lean), [GlobalIntegral.lean](lean/Fractional/GlobalIntegral.lean), [Constants.lean](lean/Fractional/Constants.lean).

### 8. Outer error summation and native-scale closure

Write $x_p=\log p/L$ and let

$$
K_{a,N}=\sum_{\substack{p,u\ {\rm prime}\\a<x_p,x_u\le\lambda}}
 \frac{16w(x_p)w(x_u)}{pu(1-x_p-x_u)^2}.
$$

Exact cancellation of the prime-logarithmic masses and the physical fiber estimate give

$$
C_s(N)\le
 (1+\varepsilon/8)\frac{P_J}{L}K_{a,N}
 +\frac{256N}{L^5}K_{a,N}.
$$

The same sum pays the remainder because $16\sum w(x_p)w(x_u)/(pu)\le K_{a,N}$, and the remaining coefficient divided by $P_J/L$ tends to zero. A fixed endpoint $0.3<a<\alpha$ and a fixed positive budget gap are chosen before taking $N$ large, which closes the actual arithmetic estimate on its native scale.

Lean: [PrimeReciprocal.lean](lean/Fractional/PrimeReciprocal.lean), [PrimeOuterRemainder.lean](lean/Fractional/PrimeOuterRemainder.lean), [ActualOuterEstimate.lean](lean/Fractional/ActualOuterEstimate.lean), [CostBudgetNormalization.lean](lean/Fractional/CostBudgetNormalization.lean).

## Results and limits

Put $\kappa_{64}=199791586544453/2000000000000000=0.0998957932722265$.
For every fixed shell and every $\varepsilon>0$, the formal result is

$$
C_s(N)\le(\kappa_{64}+\varepsilon)\frac{P_J}{\log N}
$$

for every sufficiently large even $N$, with the threshold allowed to depend on the shell and $\varepsilon$.
The declaration is `GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_kappa64_native_bound` in [ActualCostAsymptotic.lean](lean/Fractional/ActualCostAsymptotic.lean).

The separate declaration `GoldbachChowla.PublicSupplement.Fractional.actualTripleCost_eventually_le_displayed` in [ActualCostFinal.lean](lean/Fractional/ActualCostFinal.lean) proves the fixed eventual coefficient **0.0998957933**.
Both are theorems about the literal integer cost, not just its integral majorant; neither asserts an eventual arithmetic bound with coefficient exactly $\kappa_{64}$ or supplies an explicit numerical threshold.

This controls one specified three-prime by three-prime positive cost. Its identification with the relevant $F_N$, $b_K$ source/kernel subblock remains a written mathematical bridge; this release does not add a Lean identity for that correspondence.
The complete signed reflected-core inequality, payment for the remaining net contributions, and an unconditional proof of Goldbach remain open. No global optimality of the marking weight is claimed.

## Verification and reproduction

The release preserves **64 supplementary Lean source files byte-for-byte** from the verified snapshot. [verification.json](verification/verification.json) records release verification, and [source_manifest.json](verification/source_manifest.json) records source hashes.
The supplementary check compiles these modules and checks the transitive axiom dependencies of printed terminal and supporting declarations; the allowed axioms are only `propext`, `Classical.choice` and `Quot.sound`.
The proofs use no `sorry`, `admit`, `native_decide` or new axioms. This is separate from the historical whole-declaration audit of the base project and is not presented as a whole-declaration audit of the combined repository.

Use Python 3.9 or later, Lean 4.35.0, and the locked dependencies, including Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put the pinned `lean` and `lake` executables on `PATH`, then run from the repository root:

~~~sh
cd lean
lake exe cache get
python scripts/official_build.py
cd ..
python supplements/fractional-marking-20261204/lean/verify_fractional.py --jobs 3
~~~

The supplementary verifier automatically finds the base repository's `lean` directory and the Lean executable on `PATH`. Explicit paths are also supported:

~~~sh
python supplements/fractional-marking-20261204/lean/verify_fractional.py --jobs 3 --base lean --lean-bin /path/to/lean
~~~

[IntervalMod.lean](lean/Fractional/IntervalMod.lean) is unchanged Mathlib source, with its [provenance](lean/Fractional/IntervalMod.provenance.json) and full [Apache 2.0 license](lean/Fractional/IntervalMod.mathlib-LICENSE) retained. This code and verification release does not include manuscript TeX sources or PDFs.
