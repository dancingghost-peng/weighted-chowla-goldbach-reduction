"""Exact positive-integral certificate for ../paper/SHARP_SOURCE_MASS.md.

This standard-library program checks finite rational enclosures and scalar
assembly only. It does not prove the PNT transfer, actual support classification,
the analytic source mass theorem, or any remainder bound, and does not run Lean.
"""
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

from pathlib import Path
import json
report = {
    "passed": True,
    "scope": "Finite rational positive-integral and scalar checks only; arithmetic PNT/actual-source transfer is a paper argument.",
    "high_grid_each_axis": mesh,
    "high_polygon_area": str(area_sum),
    "high_integral_upper_charge": charge_sum,
    "high_integral_upper": str(U_H),
    "balanced_series_order": 32,
    "balanced_integral_upper": str(U_B),
    "actual_rank4plus_loss_input": str(d4plus),
    "new_loss_upper_scalar": str(D_new),
    "new_mass_lower_scalar": str(c_P),
    "paper_mass_decimal": float(c_P),
    "all_orders_tail_note": "The universal coefficient bound is proved in the paper; finite iterations alone are not its proof.",
    "this_program_formalizes_analysis": False,
    "this_program_runs_lean": False,
    "this_program_proves_complete_R_bound": False,
}
output=Path(__file__).with_name("sharp_source_mass_certificate.json")
output.write_text(json.dumps(report,indent=2,ensure_ascii=True),encoding="utf-8")
print(json.dumps(report,indent=2,ensure_ascii=True))
