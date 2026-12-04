import GoldbachChowla.Analytic.MoebiusDirichletBoundary

/-! Absolute summability of the actual real Moebius Dirichlet series,
strictly to the right of one. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

private theorem real_dirichlet_summable_of_LSeriesSummable (f : ℕ → ℝ)
    (hf0 : f 0 = 0) (σ : ℝ)
    (h : LSeriesSummable (fun n : ℕ => Complex.ofReal (f n)) (Complex.ofReal σ)) :
    Summable (fun n : ℕ => f n / (n : ℝ) ^ σ) := by
  have hterm : (fun n : ℕ => Complex.ofReal (f n / (n : ℝ) ^ σ)) =
      LSeries.term (fun n : ℕ => Complex.ofReal (f n)) (Complex.ofReal σ) := by
    funext n
    exact (real_LSeries_term_eq f hf0 σ n).symm
  apply Complex.summable_ofReal.mp
  rw [hterm]
  exact h

theorem moebius_real_dirichlet_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ σ) := by
  apply real_dirichlet_summable_of_LSeriesSummable _ (by simp) σ
  have hs : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ))
      (Complex.ofReal σ) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hσ)
  simpa only [Complex.ofReal_intCast] using hs

theorem moebius_log_real_dirichlet_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ =>
      (ArithmeticFunction.moebius n : ℝ) * Real.log n / (n : ℝ) ^ σ) := by
  apply real_dirichlet_summable_of_LSeriesSummable _ (by simp) σ
  have hf : (fun n : ℕ => Complex.ofReal ((ArithmeticFunction.moebius n : ℝ) * Real.log n)) =
      LSeries.logMul (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) := by
    funext n
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.natCast_log, LSeries.logMul]
    ring
  rw [hf]
  apply LSeriesSummable_logMul_of_lt_re
  rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
  exact_mod_cast hσ

end GoldbachChowla
