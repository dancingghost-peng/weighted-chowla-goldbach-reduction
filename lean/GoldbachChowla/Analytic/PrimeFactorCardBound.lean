import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Elementary logarithmic and divisor-count bounds for the number of
distinct prime factors.  No prime-distribution theorem is used. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem primeFactors_card_le_log {n : ℕ} (hn : n ≠ 0) :
    (n.primeFactors.card : ℝ) ≤ Real.log n/Real.log 2 := by
  have hpow : 2^n.primeFactors.card ≤ n := by
    have hp : (∏ _p ∈ n.primeFactors, (2 : ℕ)) ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
    simpa only [Finset.prod_const] using hp.trans hprod
  have hpowR : (2 : ℝ)^n.primeFactors.card ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpowR
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

theorem primeFactors_card_le_divisors_card (n : ℕ) :
    n.primeFactors.card ≤ n.divisors.card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hprime,hdvd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_divisors.mpr ⟨hdvd,hn⟩

end GoldbachChowla
