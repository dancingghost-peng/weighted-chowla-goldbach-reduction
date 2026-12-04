import GoldbachChowla.Certificate.CellPartitionRows
import GoldbachChowla.Certificate.DensityReduction

/-! The final two integral estimates are now genuine kernel-certified
conclusions. Only the three remaining mesh rows are premises here. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem actual_density_lower_of_three_integral_bounds
    (h2 : actualDensityLoss 2 ≤ 69172732674553/10^14)
    (h3 : actualDensityLoss 3 ≤ 7158299051598/10^14)
    (h4 : actualDensityLoss 4 ≤ 245755179053/10^14) :
    2925995311963/12500000000000 ≤ actualDensity :=
  actual_density_lower_of_five_integral_bounds h2 h3 h4
    Certificate.actualDensityLoss_five_le_recorded
    Certificate.actualDensityLoss_six_le_recorded

end GoldbachChowla
