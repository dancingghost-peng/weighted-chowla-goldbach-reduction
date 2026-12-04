import ErdosStraus.BombieriVinogradov.PNT.ZetaBounds
import GoldbachChowla.Analytic.RegularizedInverseZeta

/-! A polynomial logarithmic bound for the actual regularized reciprocal of
zeta throughout the high part of a zero-free strip. -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Topology

namespace GoldbachChowla

private theorem inverseZeta_right_bound {A C σ t : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hb : ∀ {σ : ℝ}, σ ∈ Ioc 1 2 → ∀ t : ℝ, 3 < |t| →
      1 / ‖riemannZeta (σ + t * Complex.I)‖ ≤
        C * (σ - 1) ^ (-(3 : ℝ) / 4) * (Real.log |t|) ^ ((1 : ℝ) / 4))
    (ht : 3 < |t|) (hσ : σ ≤ 2)
    (hright : 1 + A / (Real.log |t|) ^ 9 ≤ σ) :
    1 / ‖riemannZeta (σ + t * Complex.I)‖ ≤
      (C / A) * (Real.log |t|) ^ 10 := by
  have hL : 1 < Real.log |t| := logt_gt_one ht.le
  have hL9 : 0 < (Real.log |t|) ^ 9 := by positivity
  have hgap : A / (Real.log |t|) ^ 9 ≤ σ - 1 := by linarith
  have hd : 0 < σ - 1 := lt_of_lt_of_le (div_pos hA hL9) hgap
  have hpowd : (σ - 1) ^ (-(3 : ℝ) / 4) ≤ 1 / (σ - 1) := by
    calc
      _ ≤ (σ - 1) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hd (by linarith) (by norm_num)
      _ = _ := by rw [Real.rpow_neg_one, one_div]
  have hpowL : (Real.log |t|) ^ ((1 : ℝ) / 4) ≤ Real.log |t| := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL.le
      (by norm_num : (1 : ℝ) / 4 ≤ 1)
  have hrec : 1 / (σ - 1) ≤ (Real.log |t|) ^ 9 / A := by
    calc
      _ ≤ 1 / (A / (Real.log |t|) ^ 9) :=
        one_div_le_one_div_of_le (div_pos hA hL9) hgap
      _ = _ := by field_simp
  calc
    _ ≤ C * (σ - 1) ^ (-(3 : ℝ) / 4) * (Real.log |t|) ^ ((1 : ℝ) / 4) :=
      hb ⟨by linarith, hσ⟩ t ht
    _ ≤ C * (1 / (σ - 1)) * Real.log |t| := by gcongr
    _ ≤ C * ((Real.log |t|) ^ 9 / A) * Real.log |t| := by gcongr
    _ = _ := by ring

/-- For high imaginary parts, a fixed logarithmic zero-free strip has a
uniform tenth-power logarithmic bound for the regularized reciprocal. -/
theorem exists_high_strip_regularizedInverseZeta_bound :
    ∃ A : ℝ, A ∈ Ioc 0 (1 / 2) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (σ t : ℝ), 3 < |t| → σ ∈ Icc (1 - A / (Real.log |t|) ^ 9) 2 →
        riemannZeta (σ + t * Complex.I) ≠ 0 ∧
        ‖regularizedInverseZeta (σ + t * Complex.I)‖ ≤
          C * (Real.log |t|) ^ 10 := by
  obtain ⟨Ai, hAi, Ci, hCi, hi⟩ := ZetaInvBnd
  obtain ⟨Az, hAz, hz⟩ := ZetaZeroFree
  obtain ⟨Cr, hCr, hr⟩ := ZetaInvBound2
  let A := min Ai Az
  have hA : 0 < A := lt_min hAi.1 hAz.1
  refine ⟨A, ⟨hA, (min_le_left Ai Az).trans hAi.2⟩,
    Ci + Cr / Ai, add_pos hCi (div_pos hCr hAi.1), ?_⟩
  intro σ t ht hσ
  have hL : 1 < Real.log |t| := logt_gt_one ht.le
  have hL9 : 0 < (Real.log |t|) ^ 9 := by positivity
  have hlefti : 1 - Ai / (Real.log |t|) ^ 9 ≤ σ := by
    have hfrac := div_le_div_of_nonneg_right (min_le_left Ai Az) hL9.le
    dsimp only [A] at hσ
    linarith [hσ.1]
  have hleftz : 1 - Az / (Real.log |t|) ^ 9 ≤ σ := by
    have hfrac := div_le_div_of_nonneg_right (min_le_right Ai Az) hL9.le
    dsimp only [A] at hσ
    linarith [hσ.1]
  have hne : (σ : ℂ) + t * Complex.I ≠ 1 := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
      zero_add, add_zero, Complex.one_im] at him
    norm_num [him] at ht
  have hzero : riemannZeta (σ + t * Complex.I) ≠ 0 := by
    by_cases hs : σ < 1
    · exact hz σ t ht ⟨hleftz, hs⟩
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using le_of_not_gt hs)
  refine ⟨hzero, ?_⟩
  rw [regularizedInverseZeta_of_ne_one hne, norm_div, norm_one]
  by_cases hs : σ < 1 + Ai / (Real.log |t|) ^ 9
  · have hb := hi σ t ht ⟨hlefti, hs⟩
    have hp : (Real.log |t|) ^ (7 : ℝ) ≤ (Real.log |t|) ^ 10 := by
      have hh := Real.rpow_le_rpow_of_exponent_le hL.le
        (by norm_num : (7 : ℝ) ≤ 10)
      simpa using hh
    calc
      _ ≤ Ci * (Real.log |t|) ^ (7 : ℝ) := hb
      _ ≤ Ci * (Real.log |t|) ^ 10 := mul_le_mul_of_nonneg_left hp hCi.le
      _ ≤ (Ci + Cr / Ai) * (Real.log |t|) ^ 10 :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (div_nonneg hCr.le hAi.1.le)) (by positivity)
  · have hb := inverseZeta_right_bound hAi.1 hCr hr ht hσ.2 (le_of_not_gt hs)
    calc
      _ ≤ (Cr / Ai) * (Real.log |t|) ^ 10 := hb
      _ ≤ (Ci + Cr / Ai) * (Real.log |t|) ^ 10 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCi.le) (by positivity)

end GoldbachChowla
