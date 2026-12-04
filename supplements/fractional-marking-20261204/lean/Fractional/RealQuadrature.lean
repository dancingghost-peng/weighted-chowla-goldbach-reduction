import Fractional.ChordIntegral
import Fractional.ExactWeightedBound

/-! Real integrals of each weighted bilinear chord, identified with the rational certificate.
No global integrability or partition theorem for the original kernel integral is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory
open scoped Interval BigOperators

namespace GoldbachChowla.PublicSupplement.Fractional

def nodeR (i : ℕ) : ℝ := (tightNodeQ i : ℝ)
def tightLamR : ℝ := (tightCutoffQ : ℝ)
def tightDenR : ℝ := 3 * tightLamR - 1

theorem tightNodeQ_step (i : ℕ) : tightNodeQ (i + 1) - tightNodeQ i = tightMeshQ := by
  rw [tightNodeQ_affine, tightNodeQ_affine]
  push_cast
  ring

theorem nodeR_step (i : ℕ) : nodeR (i + 1) - nodeR i = (tightMeshQ : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (tightNodeQ_step i)
  simpa only [nodeR, Rat.cast_sub] using h

theorem nodeR_lt_succ (i : ℕ) : nodeR i < nodeR (i + 1) := by
  have h := nodeR_step i
  have hp : (0 : ℝ) < (tightMeshQ : ℝ) := by norm_num [tightMeshQ]
  linarith

theorem tightDenR_pos : 0 < tightDenR := by
  norm_num [tightDenR, tightLamR, tightCutoffQ]

theorem kernel_nodeR (i j : ℕ) : kernel (nodeR i) (nodeR j) = (tightKernelQ i j : ℝ) := by
  unfold kernel tightKernelQ nodeR
  push_cast
  rfl

theorem affineWeight_nodeR (i : ℕ) :
    affineWeight tightLamR tightDenR (nodeR i) = (tightValueQ i : ℝ) := by
  unfold affineWeight tightLamR tightDenR tightValueQ nodeR
  push_cast
  rfl

theorem leftMass_nodeR (i : ℕ) :
    leftMass tightLamR tightDenR (nodeR i) (nodeR (i + 1)) = (tightLeftQ i : ℝ) := by
  unfold leftMass
  rw [nodeR_step, affineWeight_nodeR, affineWeight_nodeR]
  unfold tightLeftQ
  push_cast
  rfl

theorem rightMass_nodeR (i : ℕ) :
    rightMass tightLamR tightDenR (nodeR i) (nodeR (i + 1)) = (tightRightQ i : ℝ) := by
  unfold rightMass
  rw [nodeR_step, affineWeight_nodeR, affineWeight_nodeR]
  unfold tightRightQ
  push_cast
  rfl

def realChordCellIntegral (i j : ℕ) : ℝ :=
  16 * (∫ x in nodeR i..nodeR (i + 1), ∫ y in nodeR j..nodeR (j + 1),
    affineWeight tightLamR tightDenR x * affineWeight tightLamR tightDenR y *
      chord (nodeR i) (nodeR (i + 1))
        (chord (nodeR j) (nodeR (j + 1))
          (kernel (nodeR i) (nodeR j)) (kernel (nodeR i) (nodeR (j + 1))) y)
        (chord (nodeR j) (nodeR (j + 1))
          (kernel (nodeR (i + 1)) (nodeR j))
          (kernel (nodeR (i + 1)) (nodeR (j + 1))) y) x)

theorem realChordCellIntegral_eq (i j : ℕ) :
    realChordCellIntegral i j = (weightedCellQ i j : ℝ) := by
  unfold realChordCellIntegral
  rw [integral_weighted_rectangle_chord (ne_of_gt tightDenR_pos)
    (nodeR_lt_succ i) (nodeR_lt_succ j)]
  simp only [leftMass_nodeR, rightMass_nodeR, kernel_nodeR]
  unfold weightedCellQ
  push_cast
  rfl

theorem realChordCellIntegral_sum_eq :
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, realChordCellIntegral i j) =
      ((∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, weightedCellQ i j : ℚ) : ℝ) := by
  simp only [realChordCellIntegral_eq, Rat.cast_sum]

theorem realChordCellIntegral_sum_le :
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, realChordCellIntegral i j) ≤
      (998957932722265 : ℝ) / 10 ^ 16 := by
  rw [realChordCellIntegral_sum_eq]
  exact weightedCellQ_sum_real_le_exact

theorem realChordCellIntegral_sum_lt :
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 64, realChordCellIntegral i j) <
      (99896 : ℝ) / 10 ^ 6 := by
  exact lt_of_le_of_lt realChordCellIntegral_sum_le (by norm_num)

#print axioms realChordCellIntegral_eq
#print axioms realChordCellIntegral_sum_le
#print axioms realChordCellIntegral_sum_lt

end GoldbachChowla.PublicSupplement.Fractional
