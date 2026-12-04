import GoldbachChowla.Certificate.CellPartitionRefined
import GoldbachChowla.Certificate.SmallGrid

/-! Actual integral conclusions for the two complete small-mesh rows that
have already been evaluated by Lean kernel reduction. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.Certificate

theorem actualDensityLoss_five_le_recorded :
    actualDensityLoss 5 ≤ 13763939729/10^14 := by
  have h := actualDensityLoss_le_checkedTotal 128 5 (by norm_num) (by norm_num) selectedSixAll
  rw [six_refined_total] at h
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact h

theorem actualDensityLoss_six_le_recorded :
    actualDensityLoss 6 ≤ 1486659363/10^14 := by
  have h := actualDensityLoss_le_checkedTotal 128 6 (by norm_num) (by norm_num) selectedSevenAll
  rw [seven_refined_total] at h
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact h

end GoldbachChowla.Certificate
