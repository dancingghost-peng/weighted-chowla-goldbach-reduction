import ErdosStraus.BombieriVinogradov.SiegelWalfisz.SmoothedPerron

/-
The Mellin integrability argument is adapted from the Apache-2.0 sources
vendored in ErdosStraus/BombieriVinogradov. Those sources identify their
derivation from goldbach-lean, commit 9d4c3a4, Copyright 2026 UyNewNas, and
PrimeNumberTheoremAnd (Apache-2.0). Here the initial line is extended from
1 < sigma to 0 < sigma, with an explicit sigma-dependent majorant.
-/
set_option autoImplicit false
noncomputable section
open Set Function Filter Complex Real MeasureTheory

namespace GoldbachChowla

theorem smoothedMellin_continuous_vertical {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {ε σ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) :
    Continuous (fun t : ℝ => mellin (fun x => (Smooth1 ν ε x : ℂ)) (σ+t*I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc := (Smooth1MellinDifferentiable hν hsupp ⟨hε,hε1⟩ hpos hmass
    (s := σ+t*I) (by simpa using hσ)).continuousAt
  fun_prop

theorem inv_sq_add_sq_le_majorant (σ t : ℝ) (hσ : 0 < σ) :
    1/(σ^2+t^2) ≤ max 1 (σ^2)⁻¹/(1+t^2) := by
  have hs2 : 0 < σ^2 := sq_pos_of_pos hσ
  have hK1 : 1 ≤ max 1 (σ^2)⁻¹ := le_max_left _ _
  have hKs : 1 ≤ max 1 (σ^2)⁻¹*σ^2 := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (σ^2)⁻¹) hs2.le
    simpa only [inv_mul_cancel₀ hs2.ne'] using h
  have hKt := mul_le_mul_of_nonneg_right hK1 (sq_nonneg t)
  apply (div_le_div_iff₀ (by positivity : 0 < σ^2+t^2) (by positivity : 0 < 1+t^2)).mpr
  nlinarith

theorem smoothedMellin_integrable_vertical {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {ε σ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ => mellin (fun x => (Smooth1 ν ε x : ℂ)) (σ+t*I)) := by
  obtain ⟨c,hc,hbound⟩ := MellinOfSmooth1b hν hsupp
  apply Integrable.mono' (g := fun t : ℝ =>
    (c/ε*max 1 (σ^2)⁻¹)*(1+t^2)⁻¹)
  · exact integrable_inv_one_add_sq.const_mul _
  · exact (smoothedMellin_continuous_vertical hν hpos hsupp hmass hε hε1 hσ).aestronglyMeasurable
  · filter_upwards [] with t
    have hb : ‖mellin (fun x => (Smooth1 ν ε x : ℂ)) (σ+t*I)‖ ≤
        c/ε*1/(σ^2+t^2) := by
      convert hbound (σ/2) (by linarith) (σ+t*I) (by simpa using half_le_self hσ.le)
        (by simpa using hσ2) ε hε hε1 using 1
      simp only [mul_one, Complex.sq_norm, normSq_apply, add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, sub_self, add_zero, add_im, mul_im, zero_add, mul_inv_rev]
      ring
    calc
      _ ≤ c/ε*(1/(σ^2+t^2)) := by simpa only [mul_one, one_mul, div_eq_mul_inv, mul_assoc] using hb
      _ ≤ c/ε*(max 1 (σ^2)⁻¹/(1+t^2)) :=
        mul_le_mul_of_nonneg_left (inv_sq_add_sq_le_majorant σ t hσ) (by positivity)
      _ = _ := by ring

end GoldbachChowla
