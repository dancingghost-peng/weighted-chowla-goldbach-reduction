import Fractional.ConstantSum

/-! Identification of the integer certificate with the actual weighted chord formula. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace GoldbachChowla.PublicSupplement.Fractional
open scoped BigOperators

def tightAlphaQ : ℚ := 8 / 25
def tightCutoffQ : ℚ := 1039 / 3000
def tightMeshQ : ℚ := 79 / 192000
def tightNodeQ (i : ℕ) : ℚ := (nodeNumerator i : ℚ) / 192000
def tightValueQ (i : ℕ) : ℚ :=
  (tightCutoffQ - tightNodeQ i) / (3 * tightCutoffQ - 1)
def tightLeftQ (i : ℕ) : ℚ := tightMeshQ * (2 * tightValueQ i + tightValueQ (i + 1)) / 6
def tightRightQ (i : ℕ) : ℚ := tightMeshQ * (tightValueQ i + 2 * tightValueQ (i + 1)) / 6
def tightKernelQ (i j : ℕ) : ℚ :=
  1 / (tightNodeQ i * tightNodeQ j * (1 - tightNodeQ i - tightNodeQ j) ^ 2)
def weightedCellQ (i j : ℕ) : ℚ :=
  16 * (tightLeftQ i * tightLeftQ j * tightKernelQ i j +
    tightLeftQ i * tightRightQ j * tightKernelQ i (j + 1) +
    tightRightQ i * tightLeftQ j * tightKernelQ (i + 1) j +
    tightRightQ i * tightRightQ j * tightKernelQ (i + 1) (j + 1))

theorem tightNodeQ_affine (i : ℕ) : tightNodeQ i = tightAlphaQ + i * tightMeshQ := by
  norm_num [tightNodeQ, tightAlphaQ, tightMeshQ, nodeNumerator]
  ring

theorem tightNodeQ_endpoints : tightNodeQ 0 = tightAlphaQ ∧ tightNodeQ 64 = tightCutoffQ := by
  norm_num [tightNodeQ, tightAlphaQ, tightCutoffQ, nodeNumerator]

theorem tightValueQ_linear (i : ℕ) :
    tightValueQ i = (79 : ℚ) * (64 - i) / 7488 := by
  norm_num [tightValueQ, tightCutoffQ, tightNodeQ, nodeNumerator]
  ring

theorem tightLeftQ_linear (i : ℕ) :
    tightLeftQ i = (6241 : ℚ) / 8626176000 * (191 - 3 * i) := by
  simp only [tightLeftQ, tightValueQ_linear]
  norm_num [tightMeshQ]
  ring

theorem tightRightQ_linear (i : ℕ) :
    tightRightQ i = (6241 : ℚ) / 8626176000 * (190 - 3 * i) := by
  simp only [tightRightQ, tightValueQ_linear]
  norm_num [tightMeshQ]
  ring

theorem tightLeftQ_eq {i : ℕ} (hi : i < 64) :
    tightLeftQ i = (6241 : ℚ) / 8626176000 * leftNumerator i := by
  rw [tightLeftQ_linear]
  have h : 3 * i ≤ 191 := by omega
  simp only [leftNumerator, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]

theorem tightRightQ_eq {i : ℕ} (hi : i < 64) :
    tightRightQ i = (6241 : ℚ) / 8626176000 * rightNumerator i := by
  rw [tightRightQ_linear]
  have h : 3 * i ≤ 190 := by omega
  simp only [rightNumerator, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]

theorem tightComplementQ_eq {i j : ℕ} (hi : i ≤ 64) (hj : j ≤ 64) :
    1 - tightNodeQ i - tightNodeQ j = (complementNumerator i j : ℚ) / 192000 := by
  have h : 79 * (i + j) ≤ 69120 := by omega
  norm_num [tightNodeQ, nodeNumerator, complementNumerator, Nat.cast_sub h]
  ring

theorem tightKernelQ_eq {i j : ℕ} (hi : i ≤ 64) (hj : j ≤ 64) :
    tightKernelQ i j = (192000 : ℚ) ^ 4 / cornerDenominator i j := by
  have hn1 : (nodeNumerator i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (nodeNumerator_pos i))
  have hn2 : (nodeNumerator j : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (nodeNumerator_pos j))
  have hc : (complementNumerator i j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (complementNumerator_pos hi hj))
  unfold tightKernelQ
  rw [tightComplementQ_eq hi hj]
  unfold tightNodeQ cornerDenominator
  push_cast
  field_simp [hn1, hn2, hc]

theorem weightedCellQ_eq_fourCorner {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    weightedCellQ i j = fourCornerRational i j := by
  have hi0 : i ≤ 64 := by omega
  have hj0 : j ≤ 64 := by omega
  have hi1 : i + 1 ≤ 64 := by omega
  have hj1 : j + 1 ≤ 64 := by omega
  unfold weightedCellQ
  simp only [tightLeftQ_eq hi, tightRightQ_eq hi, tightLeftQ_eq hj, tightRightQ_eq hj,
    tightKernelQ_eq hi0 hj0, tightKernelQ_eq hi0 hj1,
    tightKernelQ_eq hi1 hj0, tightKernelQ_eq hi1 hj1]
  unfold fourCornerRational
  ring

theorem weightedCellQ_eq_cellRational {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    weightedCellQ i j = cellRational i j :=
  (weightedCellQ_eq_fourCorner hi hj).trans (cellRational_eq_fourCorner hi hj).symm

theorem weightedCellQ_sum_lt :
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, weightedCellQ i j) <
      (99896 : ℚ) / 10 ^ 6 := by
  have heq : (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, weightedCellQ i j) =
      cellRationalSum := by
    unfold cellRationalSum
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    exact weightedCellQ_eq_cellRational (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  rw [heq]
  exact cellRationalSum_lt

#print axioms weightedCellQ_eq_cellRational
#print axioms weightedCellQ_sum_lt

end GoldbachChowla.PublicSupplement.Fractional
