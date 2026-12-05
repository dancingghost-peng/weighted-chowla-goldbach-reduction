# A stronger paper lower bound for the actual source mass

Date: 2026-12-05.

This note exports the existing paper argument for the stronger arithmetic source-mass coefficient. It keeps the original source region, square correction, shell and target-unit projection. The new rank-three geometric classification and integral bounds are paper arguments; this document does not claim a Lean theorem for the stronger coefficient. The formal `paperMassDensity` closure therefore correctly retains its explicit mass premise until this argument is formalized.

## 1. Statement and actual loss decomposition

Fix an admissible shell $J_N$ and the repository's [actual source](../../../lean/GoldbachChowla/Source/IntegerWeight.lean). Let

$$
\Pi_N(n)=\mathbf1_{J_N}(n)\mathbf1_{(n,N)=1}\log n\,\mathbf1_{n\ \mathrm{prime}},
\qquad B_N(n)=\Pi_N(n)-F_N(n)\ge0.
$$

The claimed **arithmetic** bound is

$$
\liminf_{\substack{N\to\infty\\2\mid N}}
\frac{\sum_nF_N(n)}{|J_N|}\ge c_P,
\tag{1.1}
$$

where

$$
c_P=
\frac{2525476736942864594536223472245706227658319768141223470820071}
{10472365722628063936316275515825590730134687643000000000000000}
=.2411562777535514\ldots.
\tag{1.2}
$$

Equivalently, every fixed $\varepsilon>0$ gives $\sum F_N\ge(c_P-\varepsilon)|J_N|$ for all sufficiently large even $N$. This is not an asserted equality between the source mean and a continuous density.

The original pointwise results show that the negative source is squarefree, every prime factor exceeds $n^{1/8}$, and its possible factor counts are exactly among 3 through 7. Write $B_k=B_N\mathbf1_{\Omega(n)=k}$. Thus

$$
B_N=B_3+B_4+B_5+B_6+B_7
$$

as a sum of nonnegative actual arithmetic losses. Rank two and ranks at least eight vanish pointwise; the bound on source rank says nothing about reflected partner rank.

It is convenient to upper-bound the **unprojected** composite loss, with the unit projection removed but the same source region and square correction retained. Reinstating the unit projection only decreases this nonnegative loss. In contrast, deleted positive prime terms will be estimated separately.

## 2. The existing rank-four through rank-seven arithmetic certificates

The actual selected-leaf budgets, with scale $10^{14}$, give

| Number of source primes $k$ | Actual loss limsup upper bound $d_k$ |
| --- | ---: |
| 4 | $6993977084805/10^{14}$ |
| 5 | $235731065574/10^{14}$ |
| 6 | $13763939729/10^{14}$ |
| 7 | $1486659363/10^{14}$ |

Their positive sum is

$$
d_{4+}=7244958749471/10^{14}=.07244958749471.
\tag{2.1}
$$

These are not obtained by subtracting a rank-three upper bound from a total upper bound. Each is the corresponding dimension's selected-leaf estimate applied to its own nonnegative strict-prime-tuple sum.

The existing arithmetic route is explicit:

1. [SourceActualTupleSum](../../../lean/GoldbachChowla/Analytic/SourceActualTupleSum.lean) expresses each unprojected actual composite loss as a sum over strictly ordered prime tuples. A fixed factor count selects its own tuple length; there is no factorial multiplicity.
2. [SourceActualTupleCellCover](../../../lean/GoldbachChowla/Analytic/SourceActualTupleCellCover.lean) covers those same tuples by nonnegative cells in the matching dimension.
3. [SourceCertificateMassAssembly](../../../lean/GoldbachChowla/Analytic/SourceCertificateMassAssembly.lean) bounds actual prime cell masses by PNT and positive padding.
4. [SourceCertifiedGlobalMass](../../../lean/GoldbachChowla/Analytic/SourceCertifiedGlobalMass.lean), in `sourceCertificate_checkedTotal_sum`, records these integer row bounds before summing over dimensions.

Keeping a fixed row in this positive argument gives the displayed arithmetic rank bound. The new paper theorem uses that fixed-rank specialization; it does not assert that every newly named specialization is already a separate Lean terminal.

## 3. Exact rank-three geometry and the actual source region

Let $a\le b\le c$ be the three relative prime-log coordinates of a nonzero negative source. They are greater than $1/8$, sum to 1, and every proper subset sum avoids the closed band $[7/16,9/16]$. The original explicit weight has two possible nonzero cases:

1. **Balanced:** $c<7/16$. All singleton coordinates are low and all pairs are high. The actual source weight is $1-3=-2$.
2. **High:** $c>9/16$, so $a+b<7/16$. The weight is $-1+d(a,b)$, equal to $-3/5$ when $b<1/4$, and zero when $b\ge1/4$.

Consequently the rank-three loss is covered, with its actual weights, by the balanced region and

$$
\mathcal D_H=\{1/8<a\le b<1/4,\ a+b<7/16\}.
\tag{3.1}
$$

No subset-avoidance containing set is silently identified with the actual coagulation region. The reverse inclusion needed for the high-region identification has a concrete witness. Given $(a,b)\in\mathcal D_H$, set

$$
y=(1-a)/2,\qquad x=y-b.
$$

All four coordinates $a,b,x,y$ lie in $(1/8,7/16)$. The three pairs not containing $y$ are low:

$$
a+b<7/16,\quad b+x=y<7/16,\quad
a+x=(1+a-2b)/2<7/16.
$$

For the last inequality, $2b-a\ge a>1/8$. Their three complementary pairs are high; every triple is high because its complementary singleton is low. The largest coordinate is below $7/16<13/24$. Hence $(a,b,x,y)$ belongs to the original atom region, and merging $x+y=1-a-b=c$ gives the required actual coagulation point $(a,b,c)$. The balanced three-coordinate region is itself an original atom. Squarefree prime tuples have no large-square correction.

For the mass **upper** estimate it would already suffice to retain the necessary containing domains. The witness additionally explains why the classified high region is genuinely present in the original source geometry.

## 4. From these positive integrals to actual integer losses

The two sorted prime-product density integrals are

$$
I_B=\int_{\substack{a\le b\le c<7/16\\a+b+c=1}}\frac{da\,db}{abc},
\qquad
I_H=\int_{\mathcal D_H}\frac{da\,db}{ab(1-a-b)}.
\tag{4.1}
$$

All coordinates in both regions have fixed positive lower bounds. The standard positive prime-tuple PNT argument gives their **actual arithmetic** leading upper masses, with weights 2 and $3/5$:

$$
\limsup\frac{\sum_nB_3(n)}{|J_N|}\le2I_B+\frac35I_H.
\tag{4.2}
$$

Here is the transfer used in (4.2). First fix a finite positive log grid, with positive padding for the relative-log faces and strict endpoints. On each tuple box choose a true prime as the last axis; its shell interval has a fixed long proportional scale. Apply the prime number theorem on that axis, retaining the factor $\log n/\log p_{\mathrm{last}}$, and apply prime reciprocal sums on the remaining axes. This gives the reciprocal-product Jacobian in (4.1). Strict ordering reconstructs each actual integer once. Positive boundary boxes and repeated-prime sets have vanishing upper mass as the grid is refined; they are not removed merely because a continuous face has measure zero. Fix the grid before $N$, then refine it after taking the asymptotic upper bound. No shifted-prime condition or new reflected-distribution assumption occurs.

The same method is already used by the actual selected-leaf arithmetic mass proof. This paper step replaces only the rank-three row by two sharper direct positive integrals. It does not infer a subfamily mass by subtracting two inequalities.

## 5. A rigorous all-orders upper bound for the balanced integral

Put $\beta_0=7/16$, $D=5/16$, and substitute

$$
(a,b,c)=(\beta_0-Dt_1,\beta_0-Dt_2,\beta_0-Dt_3),
\quad t_i\ge0,\quad t_1+t_2+t_3=1.
$$

Every coordinate remains at least $1/8$. Ordering contributes one factor $1/6$. Positive geometric-series expansion gives

$$
I_B=\frac{D^2}{6\beta_0^3}
\sum_{k\ge0}(5/7)^k c_k,
\quad
c_k=\sum_{i+j+h=k}\frac{i!j!h!}{(k+2)!}.
\tag{5.1}
$$

The bound $c_k\le1/2$ holds for **every** $k$, not just the finitely checked indices. On the unit simplex let $h_k(t)=\sum_{i+j+h=k}t_1^it_2^jt_3^h$. The multinomial theorem gives $h_k\le(t_1+t_2+t_3)^k=1$; its integral is $c_k$, and the projection area is $1/2$.

Define the exact rational number

$$
U_B=\frac{D^2}{6\beta_0^3}
\left[\sum_{k=0}^{32}(5/7)^k c_k+
\frac12\frac{(5/7)^{33}}{1-5/7}\right].
\tag{5.2}
$$

Then $I_B\le U_B=.2400899264637228\ldots$. Thus the infinite tail has a universal proof independent of the finite certificate computation.

## 6. Positive cell interpolation for the high integral

The domain (3.1) lies in

$$
[1/8,7/32]\times[1/8,1/4],\qquad a\le b,\quad a+b\le7/16.
$$

The kernel $f(a,b)=1/[ab(1-a-b)]$ is separately convex. For fixed $b$,

$$
f(a,b)=\frac1{b(1-b)}\left(\frac1a+\frac1{1-a-b}\right),
$$

and the analogous formula holds in the other variable. Its bilinear endpoint chord on any grid rectangle is therefore an upper bound. Clip each rectangle to the positive polygon above, integrate the four bilinear basis weights exactly, and round each complete cell charge upwards at scale $10^{15}$. A $64\times64$ grid gives

$$
\operatorname{area}(\mathcal D_H)=7/1024,
\quad I_H\le U_H=343690469707155/10^{15}.
\tag{6.1}
$$

Each integrated basis weight is nonnegative. The following complete standard-library computation reproduces (5.2) and (6.1); it writes no files and checks finite rational enclosures only. The analytic connection remains Sections 3--4.

```python
from fractions import Fraction as F
from math import factorial

SCALE = 10**15

def clip(poly, A, B, C):
    out = []
    for p, q in zip(poly, poly[1:] + poly[:1]):
        fp, fq = A*p[0] + B*p[1] - C, A*q[0] + B*q[1] - C
        if fp <= 0:
            out.append(p)
        if (fp < 0 < fq) or (fq < 0 < fp):
            t = fp/(fp-fq)
            out.append((p[0]+t*(q[0]-p[0]), p[1]+t*(q[1]-p[1])))
    return out

def moments(poly):
    total = [F(0)] * 4
    if len(poly) < 3:
        return total
    p = poly[0]
    for i in range(1, len(poly)-1):
        q, r = poly[i:i+2]
        area = ((q[0]-p[0])*(r[1]-p[1])
                -(q[1]-p[1])*(r[0]-p[0]))/2
        assert area >= 0
        tri = [p, q, r]
        sx = sum(v[0] for v in tri)
        sy = sum(v[1] for v in tri)
        sxy = sum(v[0]*v[1] for v in tri)
        values = [area, area*sx/3, area*sy/3,
                  area*(sx*sy+sxy)/12]
        total = [x+y for x, y in zip(total, values)]
    return total

def kernel(a, b):
    return 1/(a*b*(1-a-b))

mesh = 64
aa = [F(1,8) + (F(7,32)-F(1,8))*i/mesh for i in range(mesh+1)]
bb = [F(1,8) + (F(1,4)-F(1,8))*i/mesh for i in range(mesh+1)]
area_sum, charge_sum = F(0), 0
for i in range(mesh):
    for j in range(mesh):
        a, b = aa[i:i+2]
        c, d = bb[j:j+2]
        poly = clip([(a,c),(b,c),(b,d),(a,d)], F(1), F(-1), F(0))
        poly = clip(poly, F(1), F(1), F(7,16))
        area, mx, my, mxy = moments(poly)
        if not area:
            continue
        area_sum += area
        basis_a = [(b/(b-a), -1/(b-a)), (-a/(b-a), 1/(b-a))]
        basis_b = [(d/(d-c), -1/(d-c)), (-c/(d-c), 1/(d-c))]
        weights = {}
        for u, (cu, du) in enumerate(basis_a):
            for v, (cv, dv) in enumerate(basis_b):
                w = cu*cv*area + du*cv*mx + cu*dv*my + du*dv*mxy
                assert w >= 0
                weights[u,v] = w
        assert sum(weights.values()) == area
        upper = sum(weights[u,v]*kernel(aa[i+u],bb[j+v])
                    for u in range(2) for v in range(2))
        charge = (upper.numerator*SCALE + upper.denominator-1)//upper.denominator
        assert F(charge,SCALE) >= upper
        charge_sum += charge
assert area_sum == F(7,1024)
assert charge_sum == 343690469707155
U_H = F(charge_sum,SCALE)

beta, D, ratio = F(7,16), F(5,16), F(5,7)
partial = F(0)
for k in range(33):
    coefficient = sum(F(factorial(i)*factorial(j)*factorial(k-i-j),
                        factorial(k+2))
                      for i in range(k+1) for j in range(k-i+1))
    assert coefficient <= F(1,2)
    partial += ratio**k * coefficient
U_B = D**2/(6*beta**3)*(partial + F(1,2)*ratio**33/(1-ratio))
d4plus = F(7244958749471,10**14)
D_new = 2*U_B + F(3,5)*U_H + d4plus
c_P = 1-D_new
expected = F(
    2525476736942864594536223472245706227658319768141223470820071,
    10472365722628063936316275515825590730134687643000000000000000)
assert c_P == expected
print("balanced upper:", U_B)
print("high upper:", U_H)
print("actual loss upper:", D_new)
print("source mass lower:", c_P)
```

The same standalone finite computation is available as [verify_sharp_source_mass.py](../certificates/verify_sharp_source_mass.py), which writes [sharp_source_mass_certificate.json](../certificates/sharp_source_mass_certificate.json). Its output checks the rational enclosures and assembly, while the actual-source classification and arithmetic PNT transfer remain the paper argument above.

## 7. Actual arithmetic assembly and unit deletion

Equations (2.1), (4.2), (5.2) and (6.1) give, by adding **disjoint nonnegative losses**,

$$
D_{\mathrm{new}}=2U_B+\frac35U_H+d_{4+}
=.7588437222464486\ldots.
\tag{7.1}
$$

There is no step of the form “total loss upper bound minus a subfamily upper bound.” The rank-three improvement is estimated directly, and the rank-four through rank-seven rows are added directly.

The unprojected positive prime mass is $(1+o(1))|J_N|$ by the prime number theorem. Restoring the target-unit projection can only remove nonnegative negative-source loss. The positive primes it deletes divide $N$, and their total log weight is at most $O(L^2)=o(|J_N|)$. Thus

$$
\liminf\frac{\sum_nF_N(n)}{|J_N|}\ge1-D_{\mathrm{new}}=c_P,
$$

which proves (1.1). The proof uses actual integer tuple masses and the original source support, not an assumed density profile or source/partner independence.

This theorem improves an ordinary source-mass input only. It gives no new bound for the reflected remainder. Combined with the separate six-price paper inputs, it justifies the **conditional** $.1159$ row and its strict margin; the required upper bound on $R$, or on $R_{\mathrm{rest}}$ after further payments, remains open. The new coefficient's Lean formalization status is unchanged by this paper export.
