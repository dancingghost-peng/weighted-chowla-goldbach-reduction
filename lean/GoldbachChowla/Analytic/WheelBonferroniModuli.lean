import GoldbachChowla.Analytic.WheelBonferroniDivisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite modulus support of the truncated actual wheel expansion. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem wheel_divisor_squarefree (a N d : ℕ) (hd : d ∣ wheelModulus a N) :
    Squarefree d := (squarefree_wheelModulus a N).squarefree_of_dvd hd

theorem wheel_divisor_primeFactors_subset (a N d : ℕ) (hd : d ∣ wheelModulus a N) :
    d.primeFactors ⊆ wheelPrimes a N := by
  rw [← wheelModulus_primeFactors]
  exact Nat.primeFactors_mono hd (wheelModulus_pos a N).ne'

/-- Every modulus of a truncation with at most `r` distinct prime factors
is bounded by the `r`-th power of the wheel's finite prime cutoff. The maximum
with one makes the statement also valid at the small degenerate targets. -/
theorem wheel_divisor_le_cutoff_pow (a N d r : ℕ)
    (hd : d ∣ wheelModulus a N)
    (hr : ArithmeticFunction.cardDistinctFactors d ≤ r) :
    d ≤ (max 1 ⌊wheelLimit a N⌋₊) ^ r := by
  have hsf := wheel_divisor_squarefree a N d hd
  have hsub := wheel_divisor_primeFactors_subset a N d hd
  have hcard : d.primeFactors.card ≤ r := by
    simpa only [cardDistinctFactors_eq_primeFactors_card] using hr
  calc
    d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsf).symm
    _ ≤ (max 1 ⌊wheelLimit a N⌋₊) ^ d.primeFactors.card := by
      apply Finset.prod_le_pow_card
      intro p hp
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2.trans
        (le_max_right _ _)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard

theorem wheel_bonferroni_modulus_bound (a N m d r : ℕ)
    (hd : d ∈ (Nat.gcd m (wheelModulus a N)).divisors)
    (hr : ArithmeticFunction.cardDistinctFactors d ≤ r) :
    Squarefree d ∧ d ≤ (max 1 ⌊wheelLimit a N⌋₊) ^ r := by
  have hdw : d ∣ wheelModulus a N :=
    (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _)
  exact ⟨wheel_divisor_squarefree a N d hdw,
    wheel_divisor_le_cutoff_pow a N d r hdw hr⟩

end GoldbachChowla
