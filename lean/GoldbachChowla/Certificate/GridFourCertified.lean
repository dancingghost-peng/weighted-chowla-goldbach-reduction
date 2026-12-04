import GoldbachChowla.Certificate.GridFour
import GoldbachChowla.Certificate.CellPartitionRefined

/-! A complete actual r=3 integral enclosure. All actual parents are
included; optional remaining refinements are bounded by their parent charge. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachChowla.Certificate

theorem actualDensityLoss_three_le_gridFour :
    actualDensityLoss 3 ≤ 6993977084805/10^14 := by
  have h := actualDensityLoss_le_checkedTotal 1024 3 (by norm_num) (by norm_num)
    selectedFourAll
  have hTotal : (checkedTotal 4 1024 selectedFourAll : ℝ) ≤ 6993977084805 := by
    exact_mod_cast gridFour_checkedTotal_upper
  have hBound := h.trans (div_le_div_of_nonneg_right hTotal (Nat.cast_nonneg scale))
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at hBound ⊢
  exact hBound

theorem actualDensityLoss_three_le_recorded :
    actualDensityLoss 3 ≤ 7158299051598/10^14 := by
  exact actualDensityLoss_three_le_gridFour.trans (by norm_num)

end GoldbachChowla.Certificate
