import GoldbachChowla.Weight.FullSign
import GoldbachChowla.Weight.Density

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GoldbachChowla

theorem actualWeightSign_proved : ActualWeightSign := by
  intro U hU
  exact weight_sign hU

theorem actualLossIntegrand_nonneg_unconditional (r : ℕ) (x : Fin r → ℝ) :
    0 ≤ actualLossIntegrand r x := actualLossIntegrand_nonneg actualWeightSign_proved r x

theorem actualDensityLoss_nonneg (r : ℕ) : 0 ≤ actualDensityLoss r := by
  exact integral_nonneg (actualLossIntegrand_nonneg_unconditional r)

theorem actualDensity_le_one : actualDensity ≤ 1 := by
  unfold actualDensity
  exact sub_le_self _ (Finset.sum_nonneg (fun r _ => actualDensityLoss_nonneg r))

end GoldbachChowla
