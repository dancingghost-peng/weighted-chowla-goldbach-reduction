import GoldbachChowla.Certificate.GridThreeCertified
import GoldbachChowla.Certificate.GridFourCertified
import GoldbachChowla.Certificate.DensityFiveCertified
import GoldbachChowla.Weight.DensitySign
import GoldbachChowla.Reflection.ScalarClosure

/-! All five nonzero loss integrals now have actual kernel-certified bounds.
No numerical integral premise is required by the density theorem. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem actual_density_lower : certifiedDensity ≤ actualDensity := by
  exact actual_density_lower_of_two_integral_bounds
    Certificate.actualDensityLoss_two_le_recorded
    Certificate.actualDensityLoss_three_le_recorded

theorem actual_density_lower_sharpened :
    23650126254228/10^14 ≤ actualDensity := by
  rw [actualDensity_eq_five]
  have h2 := Certificate.actualDensityLoss_two_le_gridThree
  have h3 := Certificate.actualDensityLoss_three_le_gridFour
  have h4 := Certificate.actualDensityLoss_four_le_gridFive
  have h5 := Certificate.actualDensityLoss_five_le_recorded
  have h6 := Certificate.actualDensityLoss_six_le_recorded
  linarith only [h2,h3,h4,h5,h6]

theorem actualDensity_pos : 0 < actualDensity :=
  (show 0 < certifiedDensity by norm_num [certifiedDensity]).trans_le actual_density_lower

theorem actualDensity_mem_unitInterval : actualDensity ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨actualDensity_pos.le, actualDensity_le_one⟩

end GoldbachChowla
