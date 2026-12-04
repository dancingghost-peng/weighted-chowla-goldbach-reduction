import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def muR (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℤ)

def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def Represents (N : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

theorem moebius_product (k u : ℕ) :
    ArithmeticFunction.moebius (k*u) =
      if k.Coprime u then ArithmeticFunction.moebius k * ArithmeticFunction.moebius u else 0 := by
  by_cases hc : k.Coprime u
  · rw [if_pos hc]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
  · rw [if_neg hc]
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hs => hc (Nat.coprime_of_squarefree_mul hs))

theorem signed_mirror (k u : ℕ) :
    muR k * muR (k*u) = if k.Coprime u then muR k ^ 2 * muR u else 0 := by
  unfold muR
  rw [moebius_product]
  split <;> push_cast <;> ring

theorem prime_detector (m : ℕ) :
    muR m * (∑ d ∈ m.divisors, muR d * Real.log d) = primeWeight m := by
  unfold muR primeWeight
  change (ArithmeticFunction.moebius m : ℝ) *
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) = _
  rw [ArithmeticFunction.sum_moebius_mul_log_eq]
  by_cases hp : m.Prime
  · simp [hp, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [if_neg hp]
    by_cases hpow : IsPrimePow m
    · simp [ArithmeticFunction.moebius_apply_isPrimePow_not_prime hpow hp]
    · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]

theorem primeWeight_nonneg (n : ℕ) : 0 ≤ primeWeight n := by
  unfold primeWeight
  split
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

end GoldbachChowla
