import GoldbachChowla.Source.IntegerWeight
import GoldbachChowla.Reflection.FiniteSplit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem actualSource_eq_zero_of_not_shell (s : Shell) (N n : ℕ)
    (hn : ¬ shellMem s N n) : actualSource s N n = 0 := by
  simp [actualSource, hn]

theorem actualSource_eq_zero_of_not_coprime (s : Shell) (N n : ℕ)
    (hn : ¬ n.Coprime N) : actualSource s N n = 0 := by
  simp [actualSource, hn]

theorem actualSource_unitSupport (s : Shell) : UnitSupport (actualSource s) := by
  intro N n hn
  exact actualSource_eq_zero_of_not_coprime s N n hn

theorem actualSource_support (s : Shell) (N n : ℕ)
    (h : actualSource s N n ≠ 0) :
    shellMem s N n ∧ n.Coprime N ∧ sourceRegion s N n := by
  by_contra hn
  exact h (by simp [actualSource, hn])

theorem sourceRegion_not_prime (s : Shell) (N n : ℕ)
    (hn : sourceRegion s N n) (hp : ¬ n.Prime) :
    exceptionalComposite s N n ∧ ¬ largeSquareCorrection n := by
  rcases hn with hprime | hcomposite
  · exact (hp hprime.2).elim
  · exact hcomposite

theorem actualSource_composite_support (s : Shell) (N n : ℕ)
    (h : actualSource s N n ≠ 0) (hp : ¬ n.Prime) :
    CoagulationRegion (logVector n n) ∧ ¬ largeSquareCorrection n := by
  obtain ⟨_, _, hE⟩ := actualSource_support s N n h
  obtain ⟨⟨_, _, hC⟩, hQ⟩ := sourceRegion_not_prime s N n hE hp
  exact ⟨hC, hQ⟩

theorem integerDivisorWeight_abs_le (n d : ℕ) :
    |integerDivisorWeight n d| ≤ (16/5 : ℝ) := by
  unfold integerDivisorWeight
  split
  · rw [abs_mul]
    have hm : |muR (smallPart n d)| ≤ 1 := by
      unfold muR
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := smallPart n d))
    calc
      _ ≤ 1 * (16/5 : ℝ) := mul_le_mul hm (abs_explicitWeight_le _)
        (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  · norm_num

theorem integerWeight_abs_le (n : ℕ) :
    |integerWeight n| ≤ (n.divisors.card : ℝ) * (16/5 : ℝ) := by
  unfold integerWeight
  split
  · simpa using mul_nonneg (Nat.cast_nonneg n.divisors.card)
      (show (0 : ℝ) ≤ 16/5 by norm_num)
  · calc
      _ ≤ ∑ d ∈ n.divisors, |integerDivisorWeight n d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ n.divisors, (16/5 : ℝ) :=
        Finset.sum_le_sum fun d _ => integerDivisorWeight_abs_le n d
      _ = _ := by simp

theorem actualSource_abs_le (s : Shell) (N n : ℕ) :
    |actualSource s N n| ≤ Real.log n * ((n.divisors.card : ℝ) * (16/5 : ℝ)) := by
  unfold actualSource
  split
  · rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (integerWeight_abs_le n) (Real.log_natCast_nonneg n)
  · simpa using mul_nonneg (Real.log_natCast_nonneg n)
      (mul_nonneg (Nat.cast_nonneg n.divisors.card) (show (0 : ℝ) ≤ 16/5 by norm_num))

theorem actualSource_abs_le_log_target (s : Shell) (N n : ℕ)
    (hn : n ∈ Finset.Ico 1 N) :
    |actualSource s N n| ≤ Real.log N * ((n.divisors.card : ℝ) * (16/5 : ℝ)) := by
  obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hn
  have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnlt.le)
  exact (actualSource_abs_le s N n).trans (mul_le_mul_of_nonneg_right hlog
    (mul_nonneg (Nat.cast_nonneg n.divisors.card) (show (0 : ℝ) ≤ 16/5 by norm_num)))

theorem actualSource_on_prime_le (s : Shell) (N : ℕ) {p : ℕ} (hp : p.Prime) :
    actualSource s N p ≤ primeWeight p := by
  unfold actualSource
  split
  · simp [integerWeight_prime hp, primeWeight, hp]
  · simpa [primeWeight, hp] using Real.log_natCast_nonneg p

theorem actualSource_prime_value (s : Shell) (N : ℕ) {p : ℕ} (hp : p.Prime)
    (hJ : shellMem s N p) (hunit : p.Coprime N) :
    actualSource s N p = Real.log p := by
  have hE : sourceRegion s N p := Or.inl ⟨hJ, hp⟩
  simp [actualSource, hJ, hunit, hE, integerWeight_prime hp]

theorem actualSource_integerWeight_ne_zero (s : Shell) (N n : ℕ)
    (hn : actualSource s N n ≠ 0) : integerWeight n ≠ 0 := by
  intro hz
  exact hn (by simp [actualSource, hz])

theorem integerWeight_ne_zero_gt_one (n : ℕ) (hn : integerWeight n ≠ 0) : 1 < n := by
  by_contra h
  exact hn (by simp [integerWeight, Nat.le_of_not_gt h])

theorem actualSource_nonzero_gt_one (s : Shell) (N n : ℕ)
    (hn : actualSource s N n ≠ 0) : 1 < n :=
  integerWeight_ne_zero_gt_one n (actualSource_integerWeight_ne_zero s N n hn)

/-- This reduction exposes the remaining integer composite-sign obligation.
It does not assert that the composite-sign premise has been discharged. -/
theorem actualSource_minorant_of_composite_sign (s : Shell) (N : ℕ)
    (hsign : ∀ n : ℕ, sourceRegion s N n → ¬ n.Prime → integerWeight n ≤ 0)
    (n : ℕ) : actualSource s N n ≤ if shellMem s N n then primeWeight n else 0 := by
  classical
  by_cases hn : shellMem s N n
  · rw [if_pos hn]
    unfold actualSource
    split
    · rename_i h
      by_cases hp : n.Prime
      · simp [integerWeight_prime hp, primeWeight, hp]
      · rw [primeWeight, if_neg hp]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg n)
          (hsign n h.2.2 hp)
    · exact primeWeight_nonneg n
  · simp [actualSource, hn]

/-- The actual prime-pair comparison follows once the displayed composite
integer-sign premise is proved; that premise remains explicit. -/
theorem actualSource_primePair_le_of_composite_sign (s : Shell) (N : ℕ)
    (hsign : ∀ n : ℕ, sourceRegion s N n → ¬ n.Prime → integerWeight n ≤ 0) :
    evalFPrimePair (actualSource s) N ≤ primePairMass s N := by
  exact evalFPrimePair_le_primePairMass (actualSource s) s N
    (fun n _ => actualSource_minorant_of_composite_sign s N hsign n)

end GoldbachChowla
