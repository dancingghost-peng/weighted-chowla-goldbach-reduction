import GoldbachChowla.Analytic.InverseZetaLow
import GoldbachChowla.Analytic.InverseZetaHigh

/-! A uniform narrow closed rectangle for the actual regularized reciprocal
of zeta. The width and norm bound are proved from the established zero-free
region, its reciprocal bounds, and compact control at bounded height. -/

set_option autoImplicit false
noncomputable section

open Set Complex
open scoped Topology

namespace GoldbachChowla

/-- The closed contour rectangle, including the removable point at one. -/
def inverseZetaRectangle (A T : ℝ) : Set ℂ :=
  (Icc (1 - A / (Real.log T) ^ 9) 2) ×ℂ (Icc (-T) T)

theorem inverseZetaRectangle_compact (A T : ℝ) :
    IsCompact (inverseZetaRectangle A T) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- Uniform analyticity and a polynomial logarithmic reciprocal bound.
The height threshold is the fixed positive number four. -/
theorem exists_inverseZetaStrip :
    ∃ A ∈ Ioc (0 : ℝ) (1 / 2), ∃ C : ℝ, 0 < C ∧
      ∀ T : ℝ, 4 ≤ T →
        AnalyticOnNhd ℂ regularizedInverseZeta (inverseZetaRectangle A T) ∧
          ∀ s ∈ inverseZetaRectangle A T,
            ‖regularizedInverseZeta s‖ ≤ C * (1 + Real.log T) ^ 10 := by
  obtain ⟨aL, haL, haLHalf, CL, hCL, hLow⟩ := inverseZeta_low_height
  obtain ⟨aH, haH, CH, hCH, hHigh⟩ :=
    exists_high_strip_regularizedInverseZeta_bound
  let A : ℝ := min aL aH
  have hA : 0 < A := lt_min haL haH.1
  have hAL : A ≤ aL := min_le_left _ _
  have hAH : A ≤ aH := min_le_right _ _
  have hAHalf : A ≤ 1 / 2 := hAL.trans haLHalf
  refine ⟨A, ⟨hA, hAHalf⟩, CL + CH, add_pos hCL hCH, ?_⟩
  intro T hT
  have hlogT : 1 < Real.log T := logt_gt_one (by linarith)
  have hTpow : 1 ≤ (Real.log T) ^ 9 := one_le_pow₀ hlogT.le
  have hdivA : A / (Real.log T) ^ 9 ≤ aL :=
    (div_le_self hA.le hTpow).trans hAL
  have hP : 1 ≤ (1 + Real.log T) ^ 10 := one_le_pow₀ (by linarith)
  have hPnonneg : 0 ≤ (1 + Real.log T) ^ 10 := hP.trans' (by norm_num)
  have hpoint : ∀ s ∈ inverseZetaRectangle A T,
      AnalyticAt ℂ regularizedInverseZeta s ∧
        ‖regularizedInverseZeta s‖ ≤ (CL + CH) * (1 + Real.log T) ^ 10 := by
    intro s hs
    have hcoords := Complex.mem_reProdIm.mp hs
    have himT : |s.im| ≤ T := abs_le.mpr hcoords.2
    by_cases htLow : |s.im| ≤ 3
    · obtain ⟨ha, hb⟩ := hLow s (by linarith [hcoords.1.1]) hcoords.1.2 htLow
      refine ⟨ha, hb.trans ?_⟩
      calc
        CL ≤ CL * (1 + Real.log T) ^ 10 := le_mul_of_one_le_right hCL.le hP
        _ ≤ (CL + CH) * (1 + Real.log T) ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) hPnonneg
    · have htHigh : 3 < |s.im| := lt_of_not_ge htLow
      have hlogt : 1 < Real.log |s.im| := logt_gt_one htHigh.le
      have hlogCompare : Real.log |s.im| ≤ Real.log T :=
        Real.log_le_log (by linarith) himT
      have hpowCompare : (Real.log |s.im|) ^ 9 ≤ (Real.log T) ^ 9 := by
        gcongr
      have hdivHigh : A / (Real.log T) ^ 9 ≤ aH / (Real.log |s.im|) ^ 9 :=
        div_le_div₀ haH.1.le hAH (by positivity) hpowCompare
      have hleftHigh : 1 - aH / (Real.log |s.im|) ^ 9 ≤ s.re := by
        linarith [hcoords.1.1]
      obtain ⟨hz, hb⟩ := hHigh s.re s.im htHigh ⟨hleftHigh, hcoords.1.2⟩
      have hzero : riemannZeta s ≠ 0 := by
        simpa only [Complex.re_add_im] using hz
      have hbound : ‖regularizedInverseZeta s‖ ≤ CH * (Real.log |s.im|) ^ 10 := by
        simpa only [Complex.re_add_im] using hb
      have hsone : s ≠ 1 := by
        intro heq
        norm_num [heq] at htHigh
      refine ⟨analyticAt_regularizedInverseZeta_of_ne_one hsone hzero, hbound.trans ?_⟩
      calc
        CH * (Real.log |s.im|) ^ 10 ≤ CH * (1 + Real.log T) ^ 10 := by
          gcongr
          linarith
        _ ≤ (CL + CH) * (1 + Real.log T) ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) hPnonneg
  exact ⟨fun s hs => (hpoint s hs).1, fun s hs => (hpoint s hs).2⟩

end GoldbachChowla
