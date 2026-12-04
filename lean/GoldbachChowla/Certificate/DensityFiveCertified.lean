import GoldbachChowla.Certificate.GridFive
import GoldbachChowla.Certificate.DensityCertified

/-! The complete k=5 numerical row, connected to the actual r=4 loss
integral through the already proved geometric checker soundness. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.Certificate

theorem actualDensityLoss_four_le_gridFive :
    actualDensityLoss 4 ≤ 235731065574/10^14 := by
  have h := actualDensityLoss_le_checkedTotal 256 4 (by norm_num) (by norm_num)
    selectedFiveAll
  rw [gridFive_checkedTotal] at h
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact h

theorem actualDensityLoss_four_le_recorded :
    actualDensityLoss 4 ≤ 245755179053/10^14 := by
  exact actualDensityLoss_four_le_gridFive.trans (by norm_num)

end GoldbachChowla.Certificate

namespace GoldbachChowla

theorem actual_density_lower_of_two_integral_bounds
    (h2 : actualDensityLoss 2 ≤ 69172732674553/10^14)
    (h3 : actualDensityLoss 3 ≤ 7158299051598/10^14) :
    2925995311963/12500000000000 ≤ actualDensity :=
  actual_density_lower_of_three_integral_bounds h2 h3
    Certificate.actualDensityLoss_four_le_recorded

end GoldbachChowla
