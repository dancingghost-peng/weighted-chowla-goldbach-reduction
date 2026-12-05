"""Exact finite certificates for the full small-prime F6 extension.

Uniform sieve, PNT and BV claims are supplied by the companion paper proof
in ../paper/F6_COMPLETE_SMALL_PRIMES.md.
This program certifies rational constants and representative local root counts.
"""
from fractions import Fraction as F
from math import prod
from pathlib import Path
import json


H, delta, gamma = F(548, 5), F(1, 1000), F(1, 100)
rho_row, sigma = F(1, 16), F(1, 1000000)
rho = F(1, 8) - sigma
h = F(1, 2) - 2 * delta
assert gamma > delta
assert F(5, 6) + 2 * rho_row == F(23, 24)
assert F(11, 6) * F(1, 32) < rho_row
assert rho_row < F(1, 8)

# N even and cofactor unit forces both small primes to be odd and distinct.
small_correction = F(3 - 1, 3 - 2) * F(5 - 1, 5 - 2)
assert small_correction == F(8, 3)
assert 2 * small_correction < 8

N = 14
cofactor_primes = [3, 5, 11, 13, 17]
cofactor = prod(cofactor_primes)
local_tests = []
for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]:
    roots = [r for r in range(p) if r % p == 0 or (N - cofactor * r) % p == 0]
    expected = 1 if (N * cofactor) % p == 0 else 2
    assert len(roots) == expected
    local_tests.append({"prime": p, "actual_roots": roots, "expected_count": expected})

endpoint_coefficient = 19200 * H / (gamma * rho_row**2)
assert endpoint_coefficient == 53870592000

external_tent_mass_upper = (F(31, 8)**2 + F(39, 10)**2) * delta**2 / (2 * h**2)
external_middle_price = H * external_tent_mass_upper / rho
assert external_middle_price == F(828182125, 15500125998)
eventual = F(107, 2000)
margin = eventual - external_middle_price
assert margin > 0

# eta0=1/(10^13 B_J): the shell integer B_J cancels from this charge.
fixed_eta_endpoint_charge = endpoint_coefficient * delta / 10**13
assert fixed_eta_endpoint_charge == F(26304, 4882812500)
assert external_middle_price + fixed_eta_endpoint_charge < eventual
fixed_eta_margin = eventual - external_middle_price - fixed_eta_endpoint_charge

# The all-small-prime integral is 3 delta^2/4, with prefactor 32/h^2.
integral_a_a_plus_b = F(3, 4) * delta**2
assert 32 * integral_a_a_plus_b / h**2 == 24 * delta**2 / h**2
new_remaining_target = F(1159, 10000) - F(8, 1000) - eventual
assert new_remaining_target == F(34, 625)

data = {
    "scope": "Finite rational/local-root certificates only; analytic arguments are in the companion paper note.",
    "delta": str(delta), "gamma": str(gamma),
    "row_sieve_exponent": str(rho_row), "partner_sieve_exponent": str(rho),
    "CRT_aggregate_error_exponent": str(F(23, 24)),
    "small_prime_singular_correction_upper": str(small_correction),
    "local_root_tests": local_tests,
    "endpoint_constant_times_B_J_delta_eta": str(endpoint_coefficient),
    "external_middle_input_note": "The exact-tent integral is independently proved elsewhere; only substitution arithmetic is checked here.",
    "external_middle_tent_mass_upper": str(external_tent_mass_upper),
    "external_middle_limsup_price_upper": str(external_middle_price),
    "external_middle_price_decimal": float(external_middle_price),
    "conditional_assembled_eventual_price": str(eventual),
    "assembled_margin_to_eventual": str(margin),
    "eta0_definition": "1/(10^13 B_J)",
    "fixed_eta_endpoint_charge": str(fixed_eta_endpoint_charge),
    "fixed_eta_margin_to_eventual": str(fixed_eta_margin),
    "conditional_remaining_target_after_F5_and_full_F6": str(new_remaining_target),
    "budget_input_note": "The target requires the separately stated paper mass and unrounded six-price inputs; no remainder bound is proved here.",
    "this_program_formalizes_analysis": False,
    "this_program_runs_lean": False,
    "all_assertions_passed": True,
}
output = Path(__file__).with_name("f6_full_small_end_certificate.json")
output.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
print(json.dumps(data, indent=2, ensure_ascii=False))
