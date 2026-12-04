import GoldbachChowla.Analytic.RegularizedInverseZeta
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Identification of the actual absolutely convergent Moebius Dirichlet
series to the right of one, including its logarithmic derivative series.
Only right limits at one are used; no absolute summability at one is asserted. -/
set_option autoImplicit false
noncomputable section
open Set Filter Complex Real
open scoped Topology

namespace GoldbachChowla

theorem real_LSeries_term_eq (f : ℕ → ℝ) (hf0 : f 0 = 0) (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n => (f n : ℂ)) (σ : ℂ) n = ((f n/(n : ℝ)^σ : ℝ) : ℂ) := by
  by_cases hn : n = 0
  · simp [hn,hf0]
  · rw [LSeries.term_of_ne_zero hn]
    simp only [ofReal_div,Complex.ofReal_cpow (Nat.cast_nonneg n),ofReal_natCast]

theorem real_LSeries_eq_re (f : ℕ → ℝ) (hf0 : f 0 = 0) (σ : ℝ)
    (h : LSeriesSummable (fun n => (f n : ℂ)) (σ : ℂ)) :
    (∑' n : ℕ, f n/(n : ℝ)^σ) = (LSeries (fun n => (f n : ℂ)) (σ : ℂ)).re := by
  rw [LSeries,re_tsum h]
  apply tsum_congr
  intro n
  rw [real_LSeries_term_eq f hf0 σ n,ofReal_re]

theorem moebius_real_dirichlet_eq {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ)/(n : ℝ)^σ) =
      (regularizedInverseZeta (σ : ℂ)).re := by
  rw [regularizedInverseZeta_eq_LSeries_moebius (by simpa using hσ)]
  exact real_LSeries_eq_re _ (by simp) σ
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hσ))

theorem deriv_regularizedInverseZeta_eq_LSeries_log {s : ℂ} (hs : 1 < s.re) :
    deriv regularizedInverseZeta s =
      -LSeries (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) s := by
  have he : regularizedInverseZeta =ᶠ[𝓝 s]
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact regularizedInverseZeta_eq_LSeries_moebius hz
  rw [he.deriv_eq]
  apply LSeries_deriv
  rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
  exact_mod_cast hs

theorem moebius_log_real_dirichlet_eq {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ)*Real.log n/(n : ℝ)^σ) =
      -(deriv regularizedInverseZeta (σ : ℂ)).re := by
  rw [deriv_regularizedInverseZeta_eq_LSeries_log (by simpa using hσ),neg_re,neg_neg]
  have hf : (fun n : ℕ => (((ArithmeticFunction.moebius n : ℝ)*Real.log n : ℝ) : ℂ)) =
      LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ)) := by
    ext n
    simp only [ofReal_mul,ofReal_intCast,Complex.natCast_log,LSeries.logMul]
    ring
  have hc : LSeries.abscissaOfAbsConv (fun n => (ArithmeticFunction.moebius n : ℂ)) <
      (σ : ℂ).re := by
    rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
    exact_mod_cast hσ
  have hsum := LSeriesSummable_logMul_of_lt_re hc
  have h := real_LSeries_eq_re (fun n => (ArithmeticFunction.moebius n : ℝ)*Real.log n)
    (by simp) σ (by simpa only [hf] using hsum)
  simpa only [hf] using h

theorem tendsto_moebius_real_dirichlet_right :
    Tendsto (fun σ : ℝ => ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ)/(n : ℝ)^σ)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have ho : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    exact continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := continuous_re.continuousAt.tendsto.comp
    (analyticAt_regularizedInverseZeta_one.continuousAt.tendsto.comp ho)
  have h' : Tendsto (fun σ : ℝ => (regularizedInverseZeta (σ : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by simpa [Function.comp_def] using h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (moebius_real_dirichlet_eq hσ).symm

theorem tendsto_moebius_log_real_dirichlet_right :
    Tendsto (fun σ : ℝ => ∑' n : ℕ,
        (ArithmeticFunction.moebius n : ℝ)*Real.log n/(n : ℝ)^σ)
      (𝓝[>] (1 : ℝ)) (𝓝 (-1)) := by
  have ho : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    exact continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := (continuous_re.continuousAt.tendsto.comp
    (analyticAt_regularizedInverseZeta_one.deriv.continuousAt.tendsto.comp ho)).neg
  have h' : Tendsto (fun σ : ℝ => -(deriv regularizedInverseZeta (σ : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 (-1)) := by simpa [Function.comp_def] using h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (moebius_log_real_dirichlet_eq hσ).symm

end GoldbachChowla
