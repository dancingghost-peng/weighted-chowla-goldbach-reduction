import Mathlib.Tactic

/-!
# Finite nonnegative weighted projection

The mean is defined by total real division, hence is zero when the total
weight is zero.  The theorems below cover that case explicitly.  These are
finite algebraic identities; they assert no estimate for a Type II kernel.
-/

namespace GoldbachChowla.TypeIIDefects

open scoped BigOperators

variable {ι : Type*}

/-- Total mass of the finite weights. -/
def weightTotal (s : Finset ι) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i

/-- Weighted mean, with Lean's total division giving value zero at mass zero. -/
noncomputable def weightedMean (s : Finset ι) (w f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * f i) / weightTotal s w

/-- Squared error with the original nonnegative weights. -/
def weightedSqError (s : Finset ι) (w f : ι → ℝ) (c : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (f i - c) ^ 2

theorem weightTotal_nonneg (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ weightTotal s w := by
  exact Finset.sum_nonneg hw

theorem weightedMean_eq_zero_of_total_eq_zero
    (s : Finset ι) (w f : ι → ℝ) (hW : weightTotal s w = 0) :
    weightedMean s w f = 0 := by
  simp [weightedMean, hW]

theorem weight_eq_zero_of_total_eq_zero
    (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : weightTotal s w = 0)
    {i : ι} (hi : i ∈ s) : w i = 0 := by
  have hle : w i ≤ weightTotal s w := by
    exact Finset.single_le_sum hw hi
  rw [hW] at hle
  exact le_antisymm hle (hw i hi)

theorem weightedSqError_eq_zero_of_total_eq_zero
    (s : Finset ι) (w f : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : weightTotal s w = 0) :
    weightedSqError s w f c = 0 := by
  unfold weightedSqError
  apply Finset.sum_eq_zero
  intro i hi
  rw [weight_eq_zero_of_total_eq_zero s w hw hW hi]
  simp

theorem weightedMean_mul_total
    (s : Finset ι) (w f : ι → ℝ) (hW : weightTotal s w ≠ 0) :
    weightedMean s w f * weightTotal s w = ∑ i ∈ s, w i * f i := by
  exact div_mul_cancel₀ _ hW

theorem weighted_centered_sum_eq_zero_of_total_ne_zero
    (s : Finset ι) (w f : ι → ℝ) (hW : weightTotal s w ≠ 0) :
    (∑ i ∈ s, w i * (f i - weightedMean s w f)) = 0 := by
  calc
    (∑ i ∈ s, w i * (f i - weightedMean s w f)) =
        (∑ i ∈ s, w i * f i) -
          weightTotal s w * weightedMean s w f := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weightTotal]
    _ = 0 := by
      rw [mul_comm (weightTotal s w), weightedMean_mul_total s w f hW]
      ring

/-- Nonnegative weights give zero centered sum also when the total mass is zero. -/
theorem weighted_centered_sum_eq_zero
    (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (f i - weightedMean s w f)) = 0 := by
  by_cases hW : weightTotal s w = 0
  · apply Finset.sum_eq_zero
    intro i hi
    rw [weight_eq_zero_of_total_eq_zero s w hw hW hi]
    simp
  · exact weighted_centered_sum_eq_zero_of_total_ne_zero s w f hW

/-- Algebraic shift identity before invoking centered orthogonality. -/
theorem weightedSqError_shift
    (s : Finset ι) (w f : ι → ℝ) (c m : ℝ) :
    weightedSqError s w f c =
      weightedSqError s w f m + weightTotal s w * (c - m) ^ 2 -
        (2 * (c - m)) * (∑ i ∈ s, w i * (f i - m)) := by
  unfold weightedSqError
  calc
    (∑ i ∈ s, w i * (f i - c) ^ 2) =
        ∑ i ∈ s, (w i * (f i - m) ^ 2 + w i * (c - m) ^ 2 -
          (2 * (c - m)) * (w i * (f i - m))) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      rfl

/-- Exact weighted Pythagoras, including zero total mass. -/
theorem weighted_pythagoras
    (s : Finset ι) (w f : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    weightedSqError s w f c =
      weightedSqError s w f (weightedMean s w f) +
        weightTotal s w * (c - weightedMean s w f) ^ 2 := by
  rw [weightedSqError_shift s w f c (weightedMean s w f),
    weighted_centered_sum_eq_zero s w f hw]
  ring

theorem weightedMean_minimizes
    (s : Finset ι) (w f : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    weightedSqError s w f (weightedMean s w f) ≤ weightedSqError s w f c := by
  rw [weighted_pythagoras s w f c hw]
  exact le_add_of_nonneg_right
    (mul_nonneg (weightTotal_nonneg s w hw) (sq_nonneg _))

/-- Exact decrease relative to any old center, rather than just monotonicity. -/
theorem weighted_error_decrease
    (s : Finset ι) (w f : ι → ℝ) (oldCenter : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    weightedSqError s w f oldCenter -
        weightedSqError s w f (weightedMean s w f) =
      weightTotal s w * (oldCenter - weightedMean s w f) ^ 2 := by
  rw [weighted_pythagoras s w f oldCenter hw]
  ring

theorem weightedSqError_nonneg
    (s : Finset ι) (w f : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ weightedSqError s w f c := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hw i hi) (sq_nonneg _)

/-- A uniform amplitude bound survives projection, including the zero-weight cell. -/
theorem weightedMean_abs_le
    (s : Finset ι) (w f : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, |f i| ≤ C) :
    |weightedMean s w f| ≤ C := by
  by_cases hW : weightTotal s w = 0
  · rw [weightedMean_eq_zero_of_total_eq_zero s w f hW]
    simpa using hC
  · have hWpos : 0 < weightTotal s w :=
      lt_of_le_of_ne (weightTotal_nonneg s w hw) (Ne.symm hW)
    have hnum : |∑ i ∈ s, w i * f i| ≤ weightTotal s w * C := by
      calc
        |∑ i ∈ s, w i * f i| ≤ ∑ i ∈ s, |w i * f i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s, w i * |f i| := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [abs_mul, abs_of_nonneg (hw i hi)]
        _ ≤ ∑ i ∈ s, w i * C := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
        _ = weightTotal s w * C := by
          rw [← Finset.sum_mul]
          rfl
    change |(∑ i ∈ s, w i * f i) / weightTotal s w| ≤ C
    rw [abs_div, abs_of_pos hWpos]
    exact (div_le_iff₀ hWpos).2 (by simpa [mul_comm] using hnum)

#print axioms weighted_centered_sum_eq_zero
#print axioms weighted_pythagoras
#print axioms weightedMean_minimizes
#print axioms weighted_error_decrease
#print axioms weightedMean_abs_le
#print axioms weightedSqError_eq_zero_of_total_eq_zero

end GoldbachChowla.TypeIIDefects
