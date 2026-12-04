import Fractional.MarkingQuadrature

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section

namespace GoldbachChowla.PublicSupplement.Fractional
open scoped BigOperators

theorem weightedCellQ_sum_le_exact :
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, weightedCellQ i j) ≤
      (998957932722265 : ℚ) / 10 ^ 16 := by
  change _ ≤ certifiedUpper
  calc
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, weightedCellQ i j) =
        cellRationalSum := by
      unfold cellRationalSum
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact weightedCellQ_eq_cellRational (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ ≤ certifiedUpper := cellRationalSum_le

theorem weightedCellQ_sum_real_le_exact :
    ((∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, weightedCellQ i j : ℚ) : ℝ) ≤
      (998957932722265 : ℝ) / 10 ^ 16 := by
  have h := (Rat.cast_le (K := ℝ)).2 weightedCellQ_sum_le_exact
  convert h using 1 <;> norm_num

#print axioms weightedCellQ_sum_le_exact
#print axioms weightedCellQ_sum_real_le_exact

end GoldbachChowla.PublicSupplement.Fractional
