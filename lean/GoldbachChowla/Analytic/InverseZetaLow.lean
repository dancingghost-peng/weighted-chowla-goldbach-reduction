import GoldbachChowla.Analytic.RegularizedInverseZeta
import ErdosStraus.BombieriVinogradov.PNT.ZetaBounds

/-! Actual control of the regularized reciprocal at bounded imaginary
height.  Compactness is applied after the pole at one has been removed. -/

set_option autoImplicit false
noncomputable section

open Set Complex
open scoped Topology

namespace GoldbachChowla

theorem inverseZeta_low_height :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 1 - a ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 →
        AnalyticAt ℂ regularizedInverseZeta s ∧
          ‖regularizedInverseZeta s‖ ≤ C := by
  obtain ⟨σ₀, hσ₀, hzero⟩ := ZetaNoZerosInBox 3
  let a : ℝ := min (1 / 2) (1 - σ₀)
  have ha : 0 < a := lt_min (by norm_num) (by linarith)
  have haHalf : a ≤ 1 / 2 := min_le_left _ _
  have haSigma : a ≤ 1 - σ₀ := min_le_right _ _
  let box : Set ℂ := (Icc (1 - a) 2) ×ℂ (Icc (-3) 3)
  have hcompact : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have hanalytic : AnalyticOnNhd ℂ regularizedInverseZeta box := by
    intro s hs
    have hcoords := Complex.mem_reProdIm.mp hs
    by_cases hsone : s = 1
    · simpa [hsone] using analyticAt_regularizedInverseZeta_one
    · apply analyticAt_regularizedInverseZeta_of_ne_one hsone
      have hzeroS := hzero s.im (abs_le.mpr hcoords.2) s.re (by linarith [hcoords.1.1])
      simpa only [Complex.re_add_im] using hzeroS
  obtain ⟨C₀, hbound⟩ := hcompact.exists_bound_of_continuousOn
    (fun s hs => (hanalytic s hs).continuousAt.continuousWithinAt)
  refine ⟨a, ha, haHalf, |C₀| + 1, by positivity, ?_⟩
  intro s hleft hright him
  have hsbox : s ∈ box := Complex.mem_reProdIm.mpr
    ⟨⟨hleft, hright⟩, abs_le.mp him⟩
  exact ⟨hanalytic s hsbox,
    (hbound s hsbox).trans (by linarith [le_abs_self C₀])⟩

end GoldbachChowla
