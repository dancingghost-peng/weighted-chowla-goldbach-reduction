import Fractional.ConstantBridge

set_option autoImplicit false
set_option maxHeartbeats 0

namespace GoldbachChowla.PublicSupplement.Fractional
open scoped BigOperators

theorem list_sum_range_eq_finset (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, Finset.sum_range_succ, ih]

theorem sum_cellCharge_eq :
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, cellCharge i j) = totalCharge := by
  calc
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, cellCharge i j) =
        ∑ i ∈ Finset.range 64, rowCharge i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (list_sum_range_eq_finset (cellCharge i) 64).symm
    _ = totalCharge := (list_sum_range_eq_finset rowCharge 64).symm

def cellRationalSum : ℚ :=
  ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, cellRational i j

theorem cellRationalSum_le : cellRationalSum ≤ certifiedUpper := by
  unfold cellRationalSum
  calc
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, cellRational i j) ≤
        ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64,
          (cellCharge i j : ℚ) / roundingScale := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact cellRational_le_charge (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ = ((∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, cellCharge i j : ℕ) : ℚ) /
        roundingScale := by
      simp only [Nat.cast_sum, Finset.sum_div]
    _ = certifiedUpper := by
      rw [sum_cellCharge_eq, totalCharge_ratio_exact]

theorem cellRationalSum_lt : cellRationalSum < (99896 : ℚ) / 10 ^ 6 :=
  lt_of_le_of_lt cellRationalSum_le certifiedUpper_lt

#print axioms cellRationalSum_le
#print axioms cellRationalSum_lt

end GoldbachChowla.PublicSupplement.Fractional
