import GoldbachChowla.Analytic.WheelBonferroniDivisors
import Mathlib.Data.Nat.ModEq

/-! Finite passage from the actual wheel indicator to the actual prime budget.
The truncated budgets are explicitly sums of actual prime progression counts.
No estimate of those counts, and in particular no BV theorem, is asserted. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem divisorBonferroni_gcd_eq_moduli (m w r : ℕ) (hw : w ≠ 0) :
    divisorBonferroni (Nat.gcd m w) r =
      ∑ d ∈ w.divisors, if d ∣ m ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then
        ArithmeticFunction.moebius d else 0 := by
  classical
  have hg : Nat.gcd m w ≠ 0 := Nat.gcd_ne_zero_right hw
  calc
    _ = ∑ d ∈ (Nat.gcd m w).divisors,
        if d ∣ m ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then
          ArithmeticFunction.moebius d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdm : d ∣ m := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left _ _)
      simp only [hdm, true_and]
    _ = _ := by
      apply Finset.sum_subset (Nat.divisors_subset_of_dvd hw (Nat.gcd_dvd_right m w))
      intro d hd hnot
      have hdm : ¬ d ∣ m := by
        intro hdm
        exact hnot (Nat.mem_divisors.mpr
          ⟨Nat.dvd_gcd hdm (Nat.dvd_of_mem_divisors hd), hg⟩)
      simp only [hdm, false_and, if_false]

def wheelTruncatedIndicator (a N m r : ℕ) : ℝ :=
  (divisorBonferroni (Nat.gcd m (wheelModulus a N)) r : ℝ)

theorem wheelTruncatedIndicator_eq_moduli (a N m r : ℕ) :
    wheelTruncatedIndicator a N m r =
      ∑ d ∈ (wheelModulus a N).divisors,
        if d ∣ m ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then muR d else 0 := by
  unfold wheelTruncatedIndicator
  rw [divisorBonferroni_gcd_eq_moduli m (wheelModulus a N) r (wheelModulus_pos a N).ne']
  push_cast
  rfl

theorem wheelTruncatedIndicator_adjacent (a N m r : ℕ) (hr : Even r) :
    wheelTruncatedIndicator a N m (r + 1) ≤
        (if m.Coprime (wheelModulus a N) then (1 : ℝ) else 0) ∧
      (if m.Coprime (wheelModulus a N) then (1 : ℝ) else 0) ≤
        wheelTruncatedIndicator a N m r := by
  have h := wheelDivisorBonferroni_adjacent a N m r hr
  unfold wheelTruncatedIndicator
  constructor
  · have hlow := h.1
    exact_mod_cast hlow
  · have hupp := h.2
    exact_mod_cast hupp

/-- Actual shell primes in the residue class of the target. -/
def wheelPrimeProgressionCount (s : Shell) (N d : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.Ico 1 N).filter Nat.Prime,
    if shellMem s N p ∧ Nat.ModEq d p N then 1 else 0

def wheelTruncatedBudget (s : Shell) (a N r : ℕ) : ℝ := by
  classical
  exact wheelMultiplier a N *
    ∑ p ∈ (Finset.Ico 1 N).filter Nat.Prime,
      if shellMem s N p then wheelTruncatedIndicator a N (N-p) r else 0

/-- Exact progression-count expansion, before applying prime distribution. -/
theorem wheelTruncatedBudget_eq_progressions (s : Shell) (a N r : ℕ) :
    wheelTruncatedBudget s a N r = wheelMultiplier a N *
      ∑ d ∈ (wheelModulus a N).divisors,
        if ArithmeticFunction.cardDistinctFactors d ≤ r then
          muR d * wheelPrimeProgressionCount s N d else 0 := by
  classical
  unfold wheelTruncatedBudget
  congr 1
  simp_rw [wheelTruncatedIndicator_eq_moduli]
  calc
    _ = ∑ p ∈ (Finset.Ico 1 N).filter Nat.Prime,
        ∑ d ∈ (wheelModulus a N).divisors,
          if shellMem s N p ∧ d ∣ N-p ∧ ArithmeticFunction.cardDistinctFactors d ≤ r
            then muR d else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hs : shellMem s N p <;> simp [hs]
    _ = ∑ d ∈ (wheelModulus a N).divisors,
        ∑ p ∈ (Finset.Ico 1 N).filter Nat.Prime,
          if shellMem s N p ∧ d ∣ N-p ∧ ArithmeticFunction.cardDistinctFactors d ≤ r
            then muR d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : ArithmeticFunction.cardDistinctFactors d ≤ r
      · rw [if_pos hd, wheelPrimeProgressionCount, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hpN : p ≤ N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.le
        have heq : d ∣ N-p ↔ Nat.ModEq d p N := (Nat.modEq_iff_dvd' hpN).symm
        by_cases hs : shellMem s N p <;>
          by_cases hc : Nat.ModEq d p N <;> simp [hs, hd, heq, hc]
      · simp [hd]

/-- Adjacent truncations enclose the actual positive wheel prime budget. -/
theorem wheelTruncatedBudget_adjacent (s : Shell) (a N r : ℕ) (hr : Even r) :
    wheelTruncatedBudget s a N (r + 1) ≤ wheelBudget s a N ∧
      wheelBudget s a N ≤ wheelTruncatedBudget s a N r := by
  classical
  have hb : wheelBudget s a N = wheelMultiplier a N *
      ∑ p ∈ (Finset.Ico 1 N).filter Nat.Prime,
        if shellMem s N p then
          (if (N-p).Coprime (wheelModulus a N) then (1 : ℝ) else 0) else 0 := by
    rw [wheelBudget, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hs : shellMem s N p <;>
      by_cases hc : (N-p).Coprime (wheelModulus a N) <;> simp [wheelSource, hs, hc]
  rw [hb]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (wheelMultiplier_nonneg a N)
    apply Finset.sum_le_sum
    intro p _
    by_cases hs : shellMem s N p
    · simp only [if_pos hs]
      exact (wheelTruncatedIndicator_adjacent a N (N-p) r hr).1
    · simp [hs]
  · apply mul_le_mul_of_nonneg_left _ (wheelMultiplier_nonneg a N)
    apply Finset.sum_le_sum
    intro p _
    by_cases hs : shellMem s N p
    · simp only [if_pos hs]
      exact (wheelTruncatedIndicator_adjacent a N (N-p) r hr).2
    · simp [hs]

end GoldbachChowla
