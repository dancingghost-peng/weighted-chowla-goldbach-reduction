import GoldbachChowla.Analytic.MoebiusContourAlgebra
import GoldbachChowla.Analytic.MoebiusContourDecay

/-! Actual parameter optimization for the three contour error terms.
All constants are fixed before the asymptotic variable X is quantified. -/

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace GoldbachChowla

theorem moebiusContourScale_tendsto :
    Tendsto moebiusContourScale atTop atTop := by
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    Real.tendsto_log_atTop

theorem moebiusContour_admissible_eventually (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop,
      3 < X ∧
        moebiusContourEpsilon c X ∈ Ioo (0 : ℝ) 1 ∧
          4 ≤ moebiusContourHeight c X := by
  have hh : Tendsto (moebiusContourHeight c) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hc moebiusContourScale_tendsto)
  filter_upwards [eventually_gt_atTop (3 : ℝ),
    moebiusContourScale_tendsto.eventually_ge_atTop 1,
    hh.eventually_ge_atTop 4] with X hX hz hheight
  refine ⟨hX, ⟨Real.exp_pos _, ?_⟩, hheight⟩
  change Real.exp (-(c / 2) * moebiusContourScale X) < 1
  apply Real.exp_lt_one_iff.mpr
  have hp : 0 < (c / 2) * moebiusContourScale X :=
    mul_pos (by positivity) (by linarith)
  nlinarith

/-- The explicitly chosen positive c is small enough for the left-edge
power saving to dominate the contour height and smoothing losses. -/
theorem moebiusContour_optimization (A : ℝ) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, 0 < d ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ X : ℝ in atTop,
        moebiusContourError A (moebiusContourEpsilon c X)
            (moebiusContourHeight c X) X ≤
          K * X * Real.exp (-d * moebiusContourScale X) := by
  let c : ℝ := min 1 (A / 4)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hcOne : c ≤ 1 := min_le_left _ _
  have hcA : c ≤ A / 4 := min_le_right _ _
  have hcpow : c ^ 10 ≤ c := by
    calc
      c ^ 10 = c * c ^ 9 := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hc.le hcOne) hc.le
      _ = c := mul_one _
  have hAten : 4 * c ^ 10 ≤ A := by linarith
  refine ⟨c, hc, c / 4, by positivity, 2049, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    moebiusContourScale_tendsto.eventually_ge_atTop 1,
    moebiusContourScale_tendsto.eventually (moebiusContour_poly_exp_absorb c hc)]
      with X hX hz hsmall
  have hXpos : 0 < X := lt_trans zero_lt_one hX
  have hb := moebiusContourError_le_exp_bound A c X hc hcOne hAten hX hz
  calc
    moebiusContourError A (moebiusContourEpsilon c X)
        (moebiusContourHeight c X) X ≤
        2049 * X * (moebiusContourScale X) ^ 10 *
          Real.exp (-(c / 2) * moebiusContourScale X) := hb
    _ = 2049 * X * ((moebiusContourScale X) ^ 10 *
          Real.exp (-(c / 2) * moebiusContourScale X)) := by ring
    _ ≤ 2049 * X * Real.exp (-(c / 4) * moebiusContourScale X) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)

end GoldbachChowla
