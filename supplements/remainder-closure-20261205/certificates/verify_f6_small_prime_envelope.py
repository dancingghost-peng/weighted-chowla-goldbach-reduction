"""Finite rational certificates for the original six-prime partner bound.

The companion paper note supplies the universal algebraic and analytic proofs.
See ../paper/F6_COMPLETE_SMALL_PRIMES.md for the complete parameter family;
this program retains the earlier narrow-family finite checks.
This script checks constants and exact finite configurations, not BV or PNT.
"""
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from pathlib import Path
from random import Random
import json


def all_subsets(n):
    for k in range(n + 1):
        for ids in combinations(range(n), k):
            yield ids


def original_kernel(u):
    head = F(0)
    for ids in all_subsets(len(u)):
        s = sum((u[i] for i in ids), F(0))
        if s < F(1, 2):
            head += (-1) ** len(ids) * s
    return -(-1) ** len(u) * head


def g(T, a, b):
    ans = F(0)
    for ids in all_subsets(2):
        x = T + sum(([a, b][i] for i in ids), F(0))
        if x < F(1, 2):
            ans += (-1) ** len(ids) * x
    return ans


def check_configuration(u):
    assert len(u) == 6 and sum(u) == 1
    a, b = u[:2]
    assert a <= b
    assert min(u[2:]) >= F(1, 100)
    for ids in all_subsets(6):
        if sum((u[i] for i in ids), F(0)) == F(1, 2):
            return None
    B = u[2:]
    head_from_fibers = F(0)
    for ids in all_subsets(4):
        T = sum((B[i] for i in ids), F(0))
        head_from_fibers += (-1) ** len(ids) * g(T, a, b)
    ker = original_kernel(u)
    assert ker == -head_from_fibers
    assert -2 * a <= ker <= 6 * a
    n13 = n22_twice = 0
    h_sum = F(0)
    for ids in all_subsets(4):
        T = sum((B[i] for i in ids), F(0))
        S = sum(B, F(0)) - T
        h = g(T, a, b) + g(S, a, b)
        assert -2 * a <= h <= 0
        if h:
            assert F(1, 2) - a - b < T < F(1, 2)
        if len(ids) == 1:
            n13 += bool(h)
        if len(ids) == 2:
            n22_twice += bool(h)
    assert n13 <= 1
    assert n22_twice % 2 == 0
    assert abs(ker) <= 2 * a * (n13 + n22_twice // 2)
    return ker


alpha, beta, gamma = F(37, 50000), F(38, 50000), F(1, 100)
H, sigma = F(548, 5), F(1, 1000000)
rho = F(1, 8) - sigma
h0 = F(1, 2) - 2 * beta
assert h0 == F(6231, 12500)
HA = F(1, 2 * 37**2)
I13 = HA * 32 * beta**2 / h0**2
I22 = HA * 32 * beta**2 / h0**2
I = I13 + I22
assert I == F(2888, 53151919209)
price = H * I / rho
assert price == F(316524800000, 6643936749205791)
margin = F(1, 20000) - price
assert margin == F(313440749205791, 132878734984115820000)
assert margin > 0
assert F(5, 6) + F(1, 5000) < 1
assert F(1, 10000) < alpha
assert 2 * gamma > 2 * beta

# A finite positive Taylor polynomial certifies log(49)<4.
exp4_partial = sum((F(4) ** k / factorial(k) for k in range(9)), F(0))
assert exp4_partial > 49

examples = [
    [alpha, beta, F(249622, 1000000), F(249624, 1000000),
     F(249626, 1000000), F(249628, 1000000)],
    [alpha, beta, F(49925, 100000), F(16, 100), F(17, 100), F(16925, 100000)],
]
example_values = [check_configuration(u) for u in examples]
assert example_values == [6 * alpha, -2 * alpha]

rng = Random(19)
checked = active = excluded = 0
for _ in range(20000):
    cuts = sorted(rng.sample(range(10000, 968500), 3))
    coordinates = [cuts[0], cuts[1] - cuts[0], cuts[2] - cuts[1], 998500 - cuts[2]]
    if min(coordinates) < 10000:
        continue
    u = [alpha, beta] + [F(x, 1000000) for x in coordinates]
    ker = check_configuration(u)
    if ker is None:
        excluded += 1
    else:
        checked += 1
        active += bool(ker)

data = {
    "scope": "Exact finite constants and configurations; no analytic theorem is machine-verified here.",
    "alpha0": str(alpha), "beta0": str(beta), "gamma": str(gamma),
    "rho": str(rho), "h0": str(h0),
    "I13_upper": str(I13), "I22_upper": str(I22),
    "weighted_partner_mass_upper": str(I),
    "limsup_price_upper": str(price), "price_decimal": float(price),
    "margin_to_eventual_0_00005": str(margin),
    "exp4_degree8_lower": str(exp4_partial),
    "kernel_endpoint_examples": [str(v) for v in example_values],
    "deterministic_regular_configurations_checked": checked,
    "nonzero_regular_configurations": active,
    "exact_subset_half_configurations_excluded": excluded,
    "external_conditional_paper_R_target": ".1159",
    "conditional_target_after_F5_and_narrow_F6_0_00005": ".10785",
    "conditional_target_after_F5_and_narrow_F6_0_0001": ".1078",
    "budget_input_note": "These scalar targets require the separately stated paper mass and unrounded six-price inputs; no remainder bound is proved here.",
    "this_program_formalizes_analysis": False,
    "this_program_runs_lean": False,
    "all_assertions_passed": True,
}
output = Path(__file__).with_name("f6_small_prime_certificate.json")
output.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
print(json.dumps(data, indent=2, ensure_ascii=False))
