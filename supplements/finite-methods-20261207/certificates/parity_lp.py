"""Finite factor-profile LP. This is a model, not a certificate for arithmetic weights.

States are partitions of T, with Ewens probabilities p(v)=prod 1/(k^m m!).
For every subprofile s of weight <= R impose E[r(s+v)]=1, where v has
Ewens law on partitions of T-|s|. All coefficients are rational. A bounded
floating-point LP solution is saved as a witness only after EXACT rational
verification of every constraint. Rational dual certificates bound the optimum.
No optimality claim relies on solver status.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
import math
from pathlib import Path

Z = math.exp(-0.25)
A = (1 + Z) ** 2
C = 16 / A**2
KAPPA = C * (A / 2 - 1)
B_EVEN = C / 2 * (1 - Z**2) * (1 - Z) ** 2


@lru_cache(None)
def partitions(total: int, maximum: int | None = None) -> tuple[tuple[int, ...], ...]:
    if total == 0:
        return ((),)
    maximum = min(total, total if maximum is None else maximum)
    return tuple((k,) + tail for k in range(maximum, 0, -1)
                 for tail in partitions(total - k, k))


def probability(shape: tuple[int, ...]) -> Fraction:
    denominator = math.prod(k**m * math.factorial(m)
                            for k, m in Counter(shape).items())
    return Fraction(1, denominator)


def kernel(shape: tuple[int, ...], total: int) -> float:
    half = math.prod(-math.expm1(-k / (2 * total)) for k in shape)
    whole = math.prod(-math.expm1(-k / total) for k in shape)
    return C * (A * half - whole)


class Interval:
    """Exact rational intervals. Only exp(-x), 0<=x<=1, is needed."""
    def __init__(self, lo, hi=None):
        self.lo = Fraction(lo)
        self.hi = Fraction(lo if hi is None else hi)

    def __add__(self, other):
        other = other if isinstance(other, Interval) else Interval(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -(other if isinstance(other, Interval) else Interval(other))

    def __rsub__(self, other):
        return Interval(other) + -self

    def __mul__(self, other):
        other = other if isinstance(other, Interval) else Interval(other)
        ends = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def reciprocal(self):
        assert 0 < self.lo
        return Interval(1/self.hi, 1/self.lo)

    def decimal_enclosure(self, places=12):
        scale = 10**places
        low = (self.lo*scale).__floor__()
        high = (self.hi*scale).__ceil__()
        return [str(Fraction(low, scale)), str(Fraction(high, scale))]


@lru_cache(None)
def exp_negative(x: Fraction) -> Interval:
    assert 0 <= x <= 1
    # Alternating series: S_19 <= exp(-x) <= S_18.
    term = Fraction(1)
    value = term
    upper = None
    for k in range(1, 20):
        term *= -x/k
        value += term
        if k == 18:
            upper = value
    return Interval(value, upper)


def certified_objectives(states, ratios, total, rows, dual_values, cap):
    z = exp_negative(Fraction(1, 4))
    a = (1+z)*(1+z)
    c = 16*(a*a).reciprocal()
    value, even = Interval(0), Interval(0)
    coefficient_lower = []
    for shape, ratio in zip(states, ratios):
        half, whole = Interval(1), Interval(1)
        for k in shape:
            half *= 1-exp_negative(Fraction(k, 2*total))
            whole *= 1-exp_negative(Fraction(k, total))
        term = total*probability(shape)*c*(a*half-whole)
        coefficient_lower.append(Fraction((term.lo*10**16).__floor__(), 10**16))
        value += term*ratio
        if len(shape) % 2 == 0:
            even += 2*term
    difference = even-value
    dual = [y if isinstance(y, Fraction)
            else Fraction(float(y)).limit_denominator(10**9) for y in dual_values]
    assert len(dual) == len(rows)
    transpose_dual = [Fraction(0) for _ in states]
    for row, y in zip(rows, dual):
        for j, q in row.items():
            transpose_dual[j] += y*q
    slacks = [max(Fraction(0), y-low)
              for y, low in zip(transpose_dual, coefficient_lower)]
    dual_bound = sum(dual)-sum((0 if len(s) == 1 else cap)*z
                               for s, z in zip(states, slacks))
    assert dual_bound <= value.hi
    optimal_interval = Interval(dual_bound, value.hi)
    return {"witness_value": value.decimal_enclosure(),
            "even_value": even.decimal_enclosure(),
            "even_minus_witness": difference.decimal_enclosure(),
            "strictly_below_even_proved": difference.lo > 0,
            "certified_optimum_enclosure": optimal_interval.decimal_enclosure(),
            "certified_optimum_width": float(value.hi-dual_bound),
            "certified_optimum_width_exact": str(value.hi-dual_bound),
            "dual_y": [str(y) for y in dual],
            "method": "exact rational arithmetic and alternating exponential series"}


def long_score(v: tuple[float, ...], cutoff: float = 0.5) -> float:
    value = 0.0
    for size in range(1, len(v) + 1):
        for subset in combinations(v, size):
            mass = sum(subset)
            if mass > cutoff:
                value += (-1) ** size * C * (A * math.exp(-mass / 2)
                                             - math.exp(-mass))
    return value


def certified_long_score(v):
    z = exp_negative(Fraction(1, 4))
    a = (1+z)*(1+z)
    c = 16*(a*a).reciprocal()
    result = Interval(0)
    for size in range(1, len(v)+1):
        for subset in combinations(v, size):
            mass = sum(subset)
            if mass > Fraction(1, 2):
                result += (-1)**size*c*(a*exp_negative(mass/2)-exp_negative(mass))
    return {"v": [str(x) for x in v], "enclosure": result.decimal_enclosure(),
            "positive": result.lo > 0, "negative": result.hi < 0}


def system(total: int, level: int):
    states = partitions(total)
    index = {state: i for i, state in enumerate(states)}
    rows = []
    for weight in range(level + 1):
        for profile in partitions(weight):
            row = {}
            for tail in partitions(total - weight):
                col = index[tuple(sorted(profile + tail, reverse=True))]
                row[col] = row.get(col, Fraction(0)) + probability(tail)
            rows.append(row)
    return states, rows


def sparse_matrix(rows, state_count):
    from scipy.sparse import csr_matrix

    rr, cc, vv = [], [], []
    for i, row in enumerate(rows):
        for j, val in row.items():
            rr.append(i)
            cc.append(j)
            vv.append(float(val))
    return csr_matrix((vv, (rr, cc)), shape=(len(rows), state_count))


def exact_check(rows, ratio, cap, prime_index, no_primes):
    return (all(0 <= r <= cap for r in ratio)
            and (not no_primes or ratio[prime_index] == 0)
            and all(sum((q * ratio[j] for j, q in row.items()), Fraction(0)) == 1
                    for row in rows))


def recover_vertex(rows, values, cap):
    """Reconstruct free coordinates by exact linear algebra, not rounding."""
    import sympy as sp
    free = [j for j, x in enumerate(values) if 1e-7 < x < cap-1e-7]
    ratio = [Fraction(0 if x < cap/2 else cap) for x in values]
    if not free:
        return ratio
    free_set = set(free)
    equations, rhs = [], []
    for row in rows:
        if not any(j in free_set for j in row):
            continue
        equations.append([sp.Rational(row.get(j, 0)) for j in free])
        rhs.append(sp.Rational(1-sum((q*ratio[j] for j, q in row.items()
                                     if j not in free_set), Fraction(0))))
    solution, parameters = sp.Matrix(equations).gauss_jordan_solve(sp.Matrix(rhs))
    if parameters.rows:
        raise ValueError("The numerical solution does not specify a unique vertex")
    for j, value in zip(free, solution):
        ratio[j] = Fraction(int(value.p), int(value.q))
    return ratio


def run(total: int, level: int, cap: int, no_primes: bool):
    import numpy as np
    from scipy.optimize import linprog

    states, rows = system(total, level)
    matrix = sparse_matrix(rows, len(states))
    prob = np.array([float(probability(s)) for s in states])
    objective = np.array([total * kernel(s, total) for s in states]) * prob
    bounds = [(0, cap) for _ in states]
    prime_index = states.index((total,))
    if no_primes:
        bounds[prime_index] = (0, 0)
    even = np.array([2 if len(s) % 2 == 0 else 0 for s in states])
    even_rational = [Fraction(int(x)) for x in even]
    assert exact_check(rows, even_rational, cap, prime_index, no_primes)
    if level == total-2 and no_primes:
        return {
            "T": total, "R": level, "cap": cap, "no_primes": no_primes,
            "states": len(states), "constraints": len(rows),
            "method": "analytic uniqueness theorem (see research note)",
            "even_objective": float(objective @ even),
            "exact_feasible_witness": True, "unique_ratio": "1+(-1)^number_of_parts",
            "odd_composite_probability": 0.0,
        }
    result = linprog(objective, A_eq=matrix, b_eq=np.ones(len(rows)),
                     bounds=bounds, method="highs",
                     options={"primal_feasibility_tolerance": 1e-9,
                              "dual_feasibility_tolerance": 1e-9})
    if not result.success:
        raise RuntimeError(result.message)
    witness = [Fraction(float(x)).limit_denominator(10**8) for x in result.x]
    verified = exact_check(rows, witness, cap, prime_index, no_primes)
    if not verified:
        try:
            witness = recover_vertex(rows, result.x, cap)
            verified = exact_check(rows, witness, cap, prime_index, no_primes)
        except (ValueError, ZeroDivisionError):
            verified = False
    even_value = float(objective @ even)
    odd_composite_mass = sum(float(probability(s)) * float(r)
                             for s, r in zip(states, witness)
                             if len(s) >= 3 and len(s) % 2 == 1)
    out = {
        "T": total, "R": level, "cap": cap, "no_primes": no_primes,
        "states": len(states), "constraints": len(rows),
        "solver_objective": float(result.fun), "even_objective": even_value,
        "below_even_by": even_value - float(result.fun),
        "exact_feasible_witness": verified,
        "witness_objective": float(objective @ np.array([float(x) for x in witness])),
        "odd_composite_probability": odd_composite_mass,
        "max_float_residual": float(np.max(np.abs(matrix @ result.x - 1))),
        "optimality": "rational primal-dual enclosure, using exponential intervals",
    }
    if verified:
        out["witness"] = [{"state": list(s), "ratio": str(r)}
                          for s, r in zip(states, witness) if r]
        out["rational_interval_certificate"] = certified_objectives(
            states, witness, total, rows, result.eqlin.marginals, cap)
    return out


def audit():
    for total in range(2, 13):
        ps = partitions(total)
        assert sum((probability(s) for s in ps), Fraction(0)) == 1
        assert sum(((-1)**len(s) * probability(s) for s in ps), Fraction(0)) == 0
        r = math.exp(-1 / (2 * total))
        closed = total * C * (1-r) * (1-r**(total-1)) * (
            A - (1+r) * (1+r**(total-1)))
        direct = sum(total * kernel(s, total) * float(probability(s)) * 2
                     for s in ps if len(s) % 2 == 0)
        assert abs(direct-closed) < 1e-12


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sizes", type=int, nargs="+", default=[8, 12, 16, 20])
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("parity_lp_results.json"))
    parser.add_argument("--verify-only", action="store_true",
                        help="Check saved primal/dual certificates without running an optimizer")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O so certificate assertions remain enabled")
    if args.verify_only:
        report = json.loads(args.output.read_text(encoding="utf-8"))
        limits = {8: Fraction(3, 10**15), 12: Fraction(8, 10**15),
                  16: Fraction(3, 10**14), 20: Fraction(3, 10**10)}
        expected = {(n, r) for n in limits for r in (n // 2, n - 2)}
        observed = set()
        count = 0
        for saved in report["runs"]:
            n, rank = saved["T"], saved["R"]
            assert (n, rank) in expected and (n, rank) not in observed
            assert saved["cap"] == 4 and saved["no_primes"] is True
            observed.add((n, rank))
            states, rows = system(n, rank)
            prime_index = states.index((n,))
            if "witness" not in saved:
                assert rank == n - 2
                ratio = [Fraction(2 if len(s) % 2 == 0 else 0) for s in states]
                assert exact_check(rows, ratio, saved["cap"], prime_index, True)
                continue
            assert rank == n // 2
            mapping = {tuple(w["state"]): Fraction(w["ratio"]) for w in saved["witness"]}
            assert len(mapping) == len(saved["witness"]) and mapping.keys() <= set(states)
            ratio = [mapping.get(s, Fraction(0)) for s in states]
            assert exact_check(rows, ratio, saved["cap"], prime_index, True)
            cert = certified_objectives(states, ratio, n, rows,
                [Fraction(y) for y in saved["rational_interval_certificate"]["dual_y"]], saved["cap"])
            assert cert["strictly_below_even_proved"]
            assert Fraction(cert["certified_optimum_width_exact"]) < limits[n]
            assert cert["certified_optimum_enclosure"] == saved["rational_interval_certificate"]["certified_optimum_enclosure"]
            count += 1
        assert observed == expected and count == len(limits)
        print(f"Verified {count} saved rational primal-dual certificates without optimization.")
        return
    audit()
    report = {
        "date": "2026-12-06", "scope": "finite Ewens factor-profile model only",
        "kappa": KAPPA, "b_even": B_EVEN,
        "parity_coefficient_improvement": B_EVEN / (KAPPA+B_EVEN),
        "odd_model_mixture_threshold": B_EVEN / (2*(KAPPA+B_EVEN)),
        "shape_long_scores": [
            {"v": v, "score": long_score(tuple(v))}
            for v in ([1/3]*3, [0.1, 0.2, 0.7], [0.2]*5)],
        "certified_shape_scores": [certified_long_score(v) for v in (
            (Fraction(1, 3),)*3,
            (Fraction(1, 10), Fraction(1, 5), Fraction(7, 10)),
            (Fraction(1, 5),)*5)],
        "runs": [],
    }
    for total in args.sizes:
        for level in (total//2, total-2):
            result = run(total, level, 4, True)
            report["runs"].append(result)
            print(json.dumps({k: v for k, v in result.items()
                              if k not in ("witness", "rational_interval_certificate")}))
            if "rational_interval_certificate" in result:
                cert = result["rational_interval_certificate"]
                print("Certified optimum:", cert["certified_optimum_enclosure"],
                      "width:", cert["certified_optimum_width"])
            args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
