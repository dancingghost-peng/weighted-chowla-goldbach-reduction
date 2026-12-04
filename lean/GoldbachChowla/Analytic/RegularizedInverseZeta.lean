import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The reciprocal of the Riemann zeta function with its removable value at
`s = 1` filled by zero.  The residue-one theorem supplies the local analytic
extension; no zero-free region or unproved arithmetic estimate is assumed. -/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace GoldbachChowla

/-- The pole-removed zeta function, with its residue value at one. -/
def regularizedZetaPole : ℂ → ℂ :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1

/-- The genuine reciprocal away from one, with its removable value at one. -/
def regularizedInverseZeta : ℂ → ℂ :=
  Function.update (fun s => 1 / riemannZeta s) 1 0

@[simp] theorem regularizedZetaPole_one : regularizedZetaPole 1 = 1 := by
  simp [regularizedZetaPole]

@[simp] theorem regularizedInverseZeta_one : regularizedInverseZeta 1 = 0 := by
  simp [regularizedInverseZeta]

theorem regularizedZetaPole_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    regularizedZetaPole s = (s - 1) * riemannZeta s := by
  exact Function.update_of_ne hs _ _

theorem regularizedInverseZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    regularizedInverseZeta s = 1 / riemannZeta s := by
  exact Function.update_of_ne hs _ _

theorem analyticAt_regularizedZetaPole_one :
    AnalyticAt ℂ regularizedZetaPole 1 := by
  have hc : ContinuousAt regularizedZetaPole 1 := by
    simpa only [regularizedZetaPole, continuousAt_update_same] using
      riemannZeta_residue_one
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc
  filter_upwards [self_mem_nhdsWithin] with s hs
  apply DifferentiableAt.congr_of_eventuallyEq
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs))
  filter_upwards [eventually_ne_nhds hs] with t ht
  exact regularizedZetaPole_of_ne_one ht

/-- This identity is valid even at zeros of zeta, using field division. -/
theorem regularizedInverseZeta_eq_div_regularizedZetaPole (s : ℂ) :
    regularizedInverseZeta s = (s - 1) / regularizedZetaPole s := by
  by_cases hs : s = 1
  · simp [hs]
  · rw [regularizedInverseZeta_of_ne_one hs, regularizedZetaPole_of_ne_one hs]
    simpa only [one_div] using
      (div_mul_cancel_left₀ (sub_ne_zero.mpr hs) (riemannZeta s)).symm

theorem analyticAt_regularizedInverseZeta_one :
    AnalyticAt ℂ regularizedInverseZeta 1 := by
  have heq : regularizedInverseZeta =
      fun s => (s - 1) / regularizedZetaPole s :=
    funext regularizedInverseZeta_eq_div_regularizedZetaPole
  rw [heq]
  exact (analyticAt_id.sub analyticAt_const).div
    analyticAt_regularizedZetaPole_one (by simp)

theorem exists_ball_analyticOnNhd_regularizedInverseZeta_one :
    ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ regularizedInverseZeta (Metric.ball 1 r) :=
  analyticAt_regularizedInverseZeta_one.exists_ball_analyticOnNhd

/-- Away from the pole, the only obstruction to analyticity of the
reciprocal is an actual zero of zeta. -/
theorem analyticAt_regularizedInverseZeta_of_ne_one {s : ℂ}
    (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    AnalyticAt ℂ regularizedInverseZeta s := by
  have ha : AnalyticAt ℂ (fun t => 1 / riemannZeta t) s :=
    analyticAt_const.div (analyticOn_riemannZeta s hs) hz
  apply ha.congr
  filter_upwards [eventually_ne_nhds hs] with t ht
  exact (regularizedInverseZeta_of_ne_one ht).symm

theorem hasDerivAt_regularizedInverseZeta_one :
    HasDerivAt regularizedInverseZeta 1 1 := by
  have heq : regularizedInverseZeta =
      fun s => (s - 1) / regularizedZetaPole s :=
    funext regularizedInverseZeta_eq_div_regularizedZetaPole
  rw [heq]
  have hn : HasDerivAt (fun s : ℂ => s - 1) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)
  simpa using hn.fun_div analyticAt_regularizedZetaPole_one.differentiableAt.hasDerivAt
    (by simp : regularizedZetaPole 1 ≠ 0)

@[simp] theorem deriv_regularizedInverseZeta_one :
    deriv regularizedInverseZeta 1 = 1 :=
  hasDerivAt_regularizedInverseZeta_one.deriv

/-- On the half-plane of absolute convergence, the regularized reciprocal
is the L-series of the actual integer-valued Moebius function. -/
theorem regularizedInverseZeta_eq_LSeries_moebius {s : ℂ} (hs : 1 < s.re) :
    regularizedInverseZeta s =
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s := by
  have hsone : s ≠ 1 := by
    intro heq
    simp [heq] at hs
  rw [regularizedInverseZeta_of_ne_one hsone]
  have hprod : riemannZeta s *
      LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
    simpa only [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] using
      (ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs)
  have hseries : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s =
      1 / riemannZeta s := by
    apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).mpr
    simpa only [mul_comm] using hprod
  exact hseries.symm

end GoldbachChowla
