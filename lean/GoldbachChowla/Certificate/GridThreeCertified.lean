import GoldbachChowla.Certificate.GridThree
import GoldbachChowla.Certificate.CellPartitionRefined

/-! The complete actual r=2 integral enclosure. Every real parent is covered;
unneeded further refinements are bounded by their proved parent charges. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.Certificate

theorem actualDensityLoss_two_le_gridThree :
    actualDensityLoss 2 ≤ 69104914996301/10^14 := by
  have h := actualDensityLoss_le_checkedTotal 4096 2 (by norm_num) (by norm_num)
    selectedThreeAll
  have hTotal : (checkedTotal 3 4096 selectedThreeAll : ℝ) ≤ 69104914996301 := by
    exact_mod_cast gridThree_checkedTotal_le_witness
  have hBound := h.trans (div_le_div_of_nonneg_right hTotal (Nat.cast_nonneg scale))
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at hBound ⊢
  exact hBound

theorem actualDensityLoss_two_le_recorded :
    actualDensityLoss 2 ≤ 69172732674553/10^14 := by
  exact actualDensityLoss_two_le_gridThree.trans (by norm_num)

end GoldbachChowla.Certificate
