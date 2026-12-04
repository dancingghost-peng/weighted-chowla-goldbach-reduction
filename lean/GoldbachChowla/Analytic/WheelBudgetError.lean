import GoldbachChowla.Analytic.WheelPrimeUnitClasses
import GoldbachChowla.Analytic.WheelBonferroniDensityDivisors
import GoldbachChowla.Analytic.TotientKernelTail

/-! The exact finite error transfer needed for wheel prime mass. This file
does not assume prime distribution: the progression errors remain explicit
finite sums, ready to be bounded by the ordinary BV theorem. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Filter

namespace GoldbachChowla

def wheelProgressionErrorSum (s : Shell) (a N r : ℕ) (I : ℝ) : ℝ :=
  ∑ d ∈ (wheelModulus a N).divisors,
    if d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then
      |wheelPrimeProgressionCount s N d - I/(d.totient : ℝ)| else 0

theorem wheelProgressionErrorSum_nonneg (s : Shell) (a N r : ℕ) (I : ℝ) :
    0 ≤ wheelProgressionErrorSum s a N r I := by
  apply Finset.sum_nonneg
  intro d _
  split_ifs <;> positivity

theorem eventually_wheelTruncatedBudget_error (s : Shell) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (I : ℝ),
      |wheelTruncatedBudget s a N r - wheelDensityTruncation a N r * I| ≤
        wheelMultiplier a N * wheelProgressionErrorSum s a N r I := by
  filter_upwards [eventually_wheelTruncatedBudget_eq_unit_progressions s a] with N hN
  intro r I
  rw [hN r, wheelDensityTruncation_eq_divisorDensity,
    wheelTruncatedDivisorDensity_eq_moduli, mul_assoc, ← mul_sub,
    abs_mul, abs_of_nonneg (wheelMultiplier_nonneg a N)]
  apply mul_le_mul_of_nonneg_left _ (wheelMultiplier_nonneg a N)
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ (wheelModulus a N).divisors,
        |(if d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then
          muR d * wheelPrimeProgressionCount s N d else 0) -
        (if d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then
          muR d/(d.totient : ℝ) else 0) * I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      by_cases h : d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r
      · simp only [if_pos h]
        calc
          _ = |muR d| * |wheelPrimeProgressionCount s N d - I/(d.totient : ℝ)| := by
            rw [← abs_mul]
            congr 1
            ring
          _ ≤ 1 * |wheelPrimeProgressionCount s N d - I/(d.totient : ℝ)| :=
            mul_le_mul_of_nonneg_right (abs_muR_le_one d) (abs_nonneg _)
          _ = _ := one_mul _
      · simp only [if_neg h, zero_mul, sub_zero, abs_zero, le_refl]

theorem abs_sub_le_of_enclosed (x l u z E : ℝ)
    (hl : l ≤ x) (hu : x ≤ u) (hlz : |l-z| ≤ E) (huz : |u-z| ≤ E) :
    |x-z| ≤ E := by
  rw [abs_le] at hlz huz ⊢
  constructor <;> linarith

theorem eventually_wheelBudget_error (s : Shell) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (I E : ℝ), Even r → 0 ≤ I →
      wheelMultiplier a N * wheelProgressionErrorSum s a N r I +
        |wheelDensityTruncation a N r - wheelLocalFactor a N| * I ≤ E →
      wheelMultiplier a N * wheelProgressionErrorSum s a N (r+1) I +
        |wheelDensityTruncation a N (r+1) - wheelLocalFactor a N| * I ≤ E →
      |wheelBudget s a N - wheelLocalFactor a N * I| ≤ E := by
  filter_upwards [eventually_wheelTruncatedBudget_error s a] with N hN
  intro r I E hr hI heven hodd
  have htransfer (j : ℕ)
      (hj : wheelMultiplier a N * wheelProgressionErrorSum s a N j I +
        |wheelDensityTruncation a N j - wheelLocalFactor a N| * I ≤ E) :
      |wheelTruncatedBudget s a N j - wheelLocalFactor a N * I| ≤ E := by
    calc
      _ = |(wheelTruncatedBudget s a N j - wheelDensityTruncation a N j * I) +
          (wheelDensityTruncation a N j - wheelLocalFactor a N) * I| := by
            congr 1
            ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ E := by
        rw [abs_mul, abs_of_nonneg hI]
        exact (add_le_add (hN j I) (le_refl _)).trans hj
  apply abs_sub_le_of_enclosed _ (wheelTruncatedBudget s a N (r+1))
    (wheelTruncatedBudget s a N r) _ _
    (wheelTruncatedBudget_adjacent s a N r hr).1
    (wheelTruncatedBudget_adjacent s a N r hr).2
  · exact htransfer (r+1) hodd
  · exact htransfer r heven

end GoldbachChowla
