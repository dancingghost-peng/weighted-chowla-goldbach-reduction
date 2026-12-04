import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Polynomial factors are absorbed by the stretched exponential after the
contour height has been expressed in the tenth root of the logarithm. -/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace GoldbachChowla

theorem moebiusContour_poly_exp_absorb (c : ℝ) (hc : 0 < c) :
    ∀ᶠ z : ℝ in atTop,
      z ^ 10 * Real.exp (-(c / 2) * z) ≤ Real.exp (-(c / 4) * z) := by
  have ht : Tendsto (fun z : ℝ => z ^ 10 * Real.exp (-(c / 4) * z))
      atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (10 : ℝ) (c / 4) (by positivity)
  filter_upwards [ht.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with z hz
  have hexp : Real.exp (-(c / 2) * z) =
      Real.exp (-(c / 4) * z) * Real.exp (-(c / 4) * z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    z ^ 10 * Real.exp (-(c / 2) * z) =
        (z ^ 10 * Real.exp (-(c / 4) * z)) * Real.exp (-(c / 4) * z) := by
      rw [hexp]
      ring
    _ ≤ 1 * Real.exp (-(c / 4) * z) :=
      mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    _ = _ := one_mul _

end GoldbachChowla
