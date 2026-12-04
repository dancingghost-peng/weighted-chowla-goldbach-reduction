import GoldbachChowla.Analytic.SmoothedMertensContourBound
import GoldbachChowla.Analytic.MoebiusContourOptimization
import ErdosStraus.BombieriVinogradov.Assembly

/-! Stretched-exponential cancellation for the actual smoothed Moebius sum.
All inverse-zeta estimates and contour obligations are proved dependencies. -/
set_option autoImplicit false
noncomputable section
open Set Filter Complex Real MeasureTheory

namespace GoldbachChowla

theorem moebiusSmoothedMertens {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : Function.support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1) :
    ∃ c > 0, ∃ d > 0, ∃ C > 0,
      ∀ᶠ X : ℝ in atTop,
        ‖moebiusSmoothedSum ν (moebiusContourEpsilon c X) X‖ ≤
          C*X*Real.exp (-d*moebiusContourScale X) := by
  obtain ⟨A,hA,C0,hC0,hbound⟩ := moebiusSmoothedSum_contour_bound hν hpos hsupp hmass
  obtain ⟨c,hc,d,hd,K,hK,hopt⟩ := moebiusContour_optimization A hA.1
  refine ⟨c,hc,d,hd,C0*K,mul_pos hC0 hK,?_⟩
  filter_upwards [moebiusContour_admissible_eventually c hc,hopt] with X hadm hoptX
  have hb := hbound hadm.1 hadm.2.1.1 hadm.2.1.2 hadm.2.2
  change ‖moebiusSmoothedSum ν (moebiusContourEpsilon c X) X‖ ≤
    C0*moebiusContourError A (moebiusContourEpsilon c X) (moebiusContourHeight c X) X at hb
  calc
    _ ≤ C0*moebiusContourError A (moebiusContourEpsilon c X) (moebiusContourHeight c X) X := hb
    _ ≤ C0*(K*X*Real.exp (-d*moebiusContourScale X)) :=
      mul_le_mul_of_nonneg_left hoptX hC0.le
    _ = _ := by ring

/-- A completely instantiated smoothing weight. There are no smoothing
admissibility or analytic hypotheses in this theorem. -/
theorem canonicalSmoothedMertens :
    ∃ c > 0, ∃ d > 0, ∃ C > 0,
      ∀ᶠ X : ℝ in atTop,
        ‖moebiusSmoothedSum BombieriVinogradov.smoothingWeight
          (moebiusContourEpsilon c X) X‖ ≤
          C*X*Real.exp (-d*moebiusContourScale X) := by
  exact moebiusSmoothedMertens BombieriVinogradov.smoothingWeight_contDiff
    BombieriVinogradov.smoothingWeight_nonneg BombieriVinogradov.smoothingWeight_support
    BombieriVinogradov.smoothingWeight_mass_one

end GoldbachChowla
