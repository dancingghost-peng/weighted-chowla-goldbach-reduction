import Fractional.RealQuadrature
import Fractional.KernelIntegral

/-! The actual weighted kernel integral, its 64-by-64 partition, and the certificate bound.
All regularity conditions are discharged from the explicit positive rectangle. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory
open scoped Interval BigOperators

namespace GoldbachChowla.PublicSupplement.Fractional

theorem nodeR_affine (i : ℕ) :
    nodeR i = (tightAlphaQ : ℝ) + (i : ℝ) * (tightMeshQ : ℝ) := by
  unfold nodeR
  rw [tightNodeQ_affine]
  push_cast
  rfl

theorem nodeR_le_nodeR {i j : ℕ} (hij : i ≤ j) : nodeR i ≤ nodeR j := by
  have hr : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hm : (0 : ℝ) < (tightMeshQ : ℝ) := by norm_num [tightMeshQ]
  rw [nodeR_affine, nodeR_affine]
  have hmul := mul_le_mul_of_nonneg_right hr hm.le
  linarith

theorem nodeR_zero : nodeR 0 = (8 : ℝ) / 25 := by
  norm_num [nodeR, tightNodeQ, nodeNumerator]

theorem nodeR_last : nodeR 64 = tightLamR := by
  norm_num [nodeR, tightNodeQ, nodeNumerator, tightLamR, tightCutoffQ]

theorem nodeR_pos (i : ℕ) : 0 < nodeR i := by
  have h : nodeR 0 ≤ nodeR i := nodeR_le_nodeR (Nat.zero_le i)
  rw [nodeR_zero] at h
  linarith

theorem nodeR_le_lam {i : ℕ} (hi : i ≤ 64) : nodeR i ≤ tightLamR := by
  simpa only [nodeR_last] using (nodeR_le_nodeR hi)

theorem nodeR_pair_lt_one {i j : ℕ} (hi : i ≤ 64) (hj : j ≤ 64) :
    nodeR i + nodeR j < 1 := by
  have h1 := nodeR_le_lam hi
  have h2 := nodeR_le_lam hj
  have hc : 2 * tightLamR < 1 := by norm_num [tightLamR, tightCutoffQ]
  linarith

def actualKernelCellIntegral (i j : ℕ) : ℝ :=
  16 * (∫ x in nodeR i..nodeR (i + 1), ∫ y in nodeR j..nodeR (j + 1),
    weightedKernel tightLamR tightDenR x y)

def globalIntegral : ℝ :=
  16 * (∫ x in nodeR 0..nodeR 64, ∫ y in nodeR 0..nodeR 64,
    weightedKernel tightLamR tightDenR x y)

def globalHingeIntegral : ℝ :=
  16 * (∫ x in (8 : ℝ) / 25..tightLamR, ∫ y in (8 : ℝ) / 25..tightLamR,
    hingeWeight tightLamR x * hingeWeight tightLamR y * kernel x y)

theorem actualAffine_eq_hinge {x : ℝ} (hx : x ≤ tightLamR) :
    affineWeight tightLamR tightDenR x = hingeWeight tightLamR x := by
  unfold affineWeight hingeWeight tightDenR
  rw [max_eq_right (sub_nonneg.mpr hx)]

theorem globalIntegral_eq_hinge : globalIntegral = globalHingeIntegral := by
  have hab : (8 : ℝ) / 25 ≤ tightLamR := by norm_num [tightLamR, tightCutoffQ]
  unfold globalIntegral globalHingeIntegral
  rw [nodeR_zero, nodeR_last]
  apply congrArg (fun z : ℝ => 16 * z)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [Set.uIcc_of_le hab] at hy
  unfold weightedKernel
  rw [actualAffine_eq_hinge hx.2, actualAffine_eq_hinge hy.2]

theorem globalWeightedKernel_outer_integrable :
    IntervalIntegrable
      (fun x => ∫ y in nodeR 0..nodeR 64, weightedKernel tightLamR tightDenR x y)
      volume (nodeR 0) (nodeR 64) := by
  exact weightedKernel_outer_integrable (nodeR_pos 0) (nodeR_pos 0)
    (nodeR_le_nodeR (by omega)) (nodeR_le_nodeR (by omega))
    (nodeR_pair_lt_one (by omega) (by omega))

theorem inner_integral_partition {x : ℝ}
    (hx : x ∈ Set.Icc (nodeR 0) (nodeR 64)) :
    (∫ y in nodeR 0..nodeR 64, weightedKernel tightLamR tightDenR x y) =
      ∑ j ∈ Finset.range 64,
        ∫ y in nodeR j..nodeR (j + 1), weightedKernel tightLamR tightDenR x y := by
  symm
  apply intervalIntegral.sum_integral_adjacent_intervals
  intro j hj
  exact weightedKernel_inner_integrable (nodeR_pos 0) (nodeR_pos j)
    (nodeR_le_nodeR (by omega)) (nodeR_lt_succ j).le
    (nodeR_pair_lt_one (by omega) (by omega)) hx

theorem outer_global_inner_integrable {i : ℕ} (hi : i < 64) :
    IntervalIntegrable
      (fun x => ∫ y in nodeR 0..nodeR 64, weightedKernel tightLamR tightDenR x y)
      volume (nodeR i) (nodeR (i + 1)) := by
  exact weightedKernel_outer_integrable (nodeR_pos i) (nodeR_pos 0)
    (nodeR_lt_succ i).le (nodeR_le_nodeR (by omega))
    (nodeR_pair_lt_one (by omega) (by omega))

theorem outer_cell_inner_integrable {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    IntervalIntegrable
      (fun x => ∫ y in nodeR j..nodeR (j + 1), weightedKernel tightLamR tightDenR x y)
      volume (nodeR i) (nodeR (i + 1)) := by
  exact weightedKernel_outer_integrable (nodeR_pos i) (nodeR_pos j)
    (nodeR_lt_succ i).le (nodeR_lt_succ j).le
    (nodeR_pair_lt_one (by omega) (by omega))

theorem outer_cell_inner_partition {i : ℕ} (hi : i < 64) :
    (∫ x in nodeR i..nodeR (i + 1), ∫ y in nodeR 0..nodeR 64,
        weightedKernel tightLamR tightDenR x y) =
      ∑ j ∈ Finset.range 64,
        ∫ x in nodeR i..nodeR (i + 1), ∫ y in nodeR j..nodeR (j + 1),
          weightedKernel tightLamR tightDenR x y := by
  calc
    _ = ∫ x in nodeR i..nodeR (i + 1),
        ∑ j ∈ Finset.range 64, ∫ y in nodeR j..nodeR (j + 1),
          weightedKernel tightLamR tightDenR x y := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (nodeR_lt_succ i).le] at hx
      apply inner_integral_partition
      exact ⟨(nodeR_le_nodeR (Nat.zero_le i)).trans hx.1,
        hx.2.trans (nodeR_le_nodeR (by omega))⟩
    _ = _ := intervalIntegral.integral_finsetSum
      (fun j hj => outer_cell_inner_integrable hi (Finset.mem_range.mp hj))

theorem globalIntegral_partition :
    globalIntegral =
      ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, actualKernelCellIntegral i j := by
  have hout :
      (∑ i ∈ Finset.range 64, ∫ x in nodeR i..nodeR (i + 1),
        ∫ y in nodeR 0..nodeR 64, weightedKernel tightLamR tightDenR x y) =
      (∫ x in nodeR 0..nodeR 64, ∫ y in nodeR 0..nodeR 64,
        weightedKernel tightLamR tightDenR x y) :=
    intervalIntegral.sum_integral_adjacent_intervals
      (fun i hi => outer_global_inner_integrable hi)
  have heq :
      (∑ i ∈ Finset.range 64, ∫ x in nodeR i..nodeR (i + 1),
        ∫ y in nodeR 0..nodeR 64, weightedKernel tightLamR tightDenR x y) =
      ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64,
        ∫ x in nodeR i..nodeR (i + 1), ∫ y in nodeR j..nodeR (j + 1),
          weightedKernel tightLamR tightDenR x y := by
    apply Finset.sum_congr rfl
    intro i hi
    exact outer_cell_inner_partition (Finset.mem_range.mp hi)
  unfold globalIntegral
  rw [← hout, heq]
  simp only [Finset.mul_sum, actualKernelCellIntegral]

theorem actualKernelCellIntegral_le_chord {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    actualKernelCellIntegral i j ≤ realChordCellIntegral i j := by
  have h := integral_weightedKernel_le_chord
    (lam := tightLamR) (d := tightDenR) tightDenR_pos (nodeR_pos i) (nodeR_pos j)
    (nodeR_lt_succ i) (nodeR_lt_succ j)
    (nodeR_pair_lt_one (by omega) (by omega))
    (nodeR_le_lam (by omega)) (nodeR_le_lam (by omega))
  unfold actualKernelCellIntegral realChordCellIntegral
  rw [integral_weighted_rectangle_chord (ne_of_gt tightDenR_pos)
    (nodeR_lt_succ i) (nodeR_lt_succ j)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem globalIntegral_le_certificate :
    globalIntegral ≤ (998957932722265 : ℝ) / 10 ^ 16 := by
  rw [globalIntegral_partition]
  calc
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, actualKernelCellIntegral i j) ≤
      ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, realChordCellIntegral i j := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact actualKernelCellIntegral_le_chord (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    _ ≤ _ := realChordCellIntegral_sum_le

theorem globalIntegral_lt : globalIntegral < (99896 : ℝ) / 10 ^ 6 :=
  lt_of_le_of_lt globalIntegral_le_certificate (by norm_num)

theorem globalHingeIntegral_le_certificate :
    globalHingeIntegral ≤ (998957932722265 : ℝ) / 10 ^ 16 := by
  rw [← globalIntegral_eq_hinge]
  exact globalIntegral_le_certificate

theorem globalHingeIntegral_lt : globalHingeIntegral < (99896 : ℝ) / 10 ^ 6 :=
  lt_of_le_of_lt globalHingeIntegral_le_certificate (by norm_num)

theorem globalHingeIntegral_lt_displayed :
    globalHingeIntegral < (998957933 : ℝ) / 10 ^ 10 :=
  lt_of_le_of_lt globalHingeIntegral_le_certificate (by norm_num)

#print axioms globalIntegral_partition
#print axioms globalIntegral_le_certificate
#print axioms globalIntegral_lt
#print axioms globalHingeIntegral_le_certificate
#print axioms globalHingeIntegral_lt
#print axioms globalHingeIntegral_lt_displayed

end GoldbachChowla.PublicSupplement.Fractional
