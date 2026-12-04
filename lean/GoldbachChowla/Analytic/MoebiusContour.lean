import GoldbachChowla.Analytic.MoebiusPerron
import ErdosStraus.BombieriVinogradov.PNT.MediumPNT

/-
The contour decomposition and Poisson-kernel majorants are adapted from
the Apache-2.0 vendored ErdosStraus/BombieriVinogradov/PNT/MediumPNT.lean,
derived from goldbach-lean commit 9d4c3a4, Copyright 2026 UyNewNas, and
PrimeNumberTheoremAnd. The present kernel is the actual inverse zeta,
regularized at one; consequently its rectangular contour has no residue.
-/
set_option autoImplicit false
noncomputable section
open Set Function Filter Complex Real MeasureTheory
open scoped ComplexOrder

namespace GoldbachChowla

theorem norm_regularizedInverseZeta_le_zeta {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖regularizedInverseZeta (σ+t*I)‖ ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hs : 1 < ((σ : ℂ)+t*I).re := by simpa using hσ
  rw [regularizedInverseZeta_eq_LSeries_moebius hs,
    ← LSeries_one_eq_riemannZeta (by simpa using hσ)]
  have hμ := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have h1 : LSeriesSummable 1 (σ : ℂ) :=
    LSeriesSummable_one_iff.mpr (by simpa using hσ)
  unfold LSeries
  apply le_trans (norm_tsum_le_tsum_norm hμ.norm)
  rw [← re_eq_norm.mpr, re_tsum h1]
  · apply Summable.tsum_mono hμ.norm
      (summable_complex_then_summable_real_part _ h1)
    intro n
    apply (LSeries.norm_term_le_of_re_le_re
      (fun n => (ArithmeticFunction.moebius n : ℂ))
      (s := (σ : ℂ)) (s' := ((σ : ℂ)+t*I)) (by simp) n).trans
    apply (LSeries.norm_term_le (g := (1 : ℕ → ℂ)) (σ : ℂ) (by
      simp only [Pi.one_apply, norm_one, norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n)))).trans_eq
    exact (re_eq_norm.mpr (LSeries.term_nonneg
      (a := (1 : ℕ → ℂ)) (by change (0 : ℂ) ≤ 1; norm_num) σ)).symm
  · exact tsum_nonneg (fun n => LSeries.term_nonneg
      (a := (1 : ℕ → ℂ)) (by change (0 : ℂ) ≤ 1; norm_num) σ)

theorem moebiusSmoothedPerronIntegrand_integrable {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {σ : ℝ} (hσ : 1 < σ) (hσ2 : σ ≤ 2) :
    Integrable (fun t : ℝ => moebiusSmoothedPerronIntegrand ν ε X (σ+t*I)) := by
  have hbound : ∀ t : ℝ,
      ‖regularizedInverseZeta (σ+t*I)*(X : ℂ)^(σ+t*I)‖ ≤
        ‖riemannZeta (σ : ℂ)‖*X^σ := by
    intro t
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
    simpa using mul_le_mul_of_nonneg_right
      (norm_regularizedInverseZeta_le_zeta hσ t) (Real.rpow_nonneg hX.le σ)
  convert (smoothedMellin_integrable_vertical hν hpos hsupp hmass hε hε1
    (by linarith) hσ2).bdd_mul (c := ‖riemannZeta (σ : ℂ)‖*X^σ)
      ?_ (ae_of_all _ hbound) using 2
  · unfold moebiusSmoothedPerronIntegrand
    ring
  · apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro t
    have hs : ((σ : ℂ)+t*I) ≠ 1 := by
      intro hh
      have := congrArg Complex.re hh
      simp at this
      linarith
    have hz := analyticAt_regularizedInverseZeta_of_ne_one hs
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))
    have hc : ContinuousAt (fun a : ℝ => regularizedInverseZeta ((σ : ℂ)+a*I)) t :=
      hz.continuousAt.comp (x := t) (by fun_prop)
    have hp : ContinuousAt (fun a : ℝ => (X : ℂ)^((σ : ℂ)+a*I)) t := by
      exact (continuousAt_const_cpow (by exact_mod_cast hX.ne')).comp
        (x := t) (by fun_prop)
    exact hc.mul hp

/-- The finite right side of an analytic rectangle equals the other three sides. -/
theorem verticalIntegral_shift_rectangle {f : ℂ → ℂ} {β σ T : ℝ}
    (hβσ : β ≤ σ) (hT : 0 ≤ T)
    (hf : HolomorphicOn f (Icc β σ ×ℂ Icc (-T) T)) :
    VIntegral f σ (-T) T =
      -HIntegral f β σ (-T) + VIntegral f β (-T) T + HIntegral f β σ T := by
  have hr : Rectangle ((β : ℂ)-T*I) ((σ : ℂ)+T*I) ⊆
      Icc β σ ×ℂ Icc (-T) T := by
    simp only [Rectangle, sub_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, sub_zero, add_re, add_zero,
      sub_im, mul_im, zero_sub, add_im, zero_add,
      uIcc_of_le hβσ, uIcc_of_le (by linarith : -T ≤ T)]
    exact subset_rfl
  have hz := hf.vanishesOnRectangle hr
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, sub_zero, add_re, add_zero,
    sub_im, mul_im, zero_sub, add_im, zero_add] at hz
  linear_combination hz

/-- A full initial line is split into its two tails and the three shifted sides. -/
theorem verticalIntegralPrime_shift_rectangle {f : ℂ → ℂ} {β σ T : ℝ}
    (hβσ : β ≤ σ) (hT : 0 ≤ T)
    (hi : Integrable (fun t : ℝ => f (σ+t*I)))
    (hf : HolomorphicOn f (Icc β σ ×ℂ Icc (-T) T)) :
    VerticalIntegral' f σ =
      (1/(2*(Real.pi : ℂ)*I)) * (I * ∫ t in Iic (-T), f (σ+t*I))
      - HIntegral' f β σ (-T)
      + (1/(2*(Real.pi : ℂ)*I)) * VIntegral f β (-T) T
      + HIntegral' f β σ T
      + (1/(2*(Real.pi : ℂ)*I)) * (I * ∫ t in Ici T, f (σ+t*I)) := by
  unfold VerticalIntegral'
  rw [verticalIntegral_split_three (-T) T hi,
    verticalIntegral_shift_rectangle hβσ hT hf]
  simp only [HIntegral', smul_eq_mul]
  ring

theorem moebiusSmoothedPerronIntegrand_holomorphicOn {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {β σ T : ℝ} (hβ : 0 < β)
    (hz : HolomorphicOn regularizedInverseZeta (Icc β σ ×ℂ Icc (-T) T)) :
    HolomorphicOn (moebiusSmoothedPerronIntegrand ν ε X) (Icc β σ ×ℂ Icc (-T) T) := by
  unfold moebiusSmoothedPerronIntegrand
  apply DifferentiableOn.mul
  · apply hz.mul
    intro s hs
    exact (Smooth1MellinDifferentiable hν hsupp ⟨hε,hε1⟩ hpos hmass
      (lt_of_lt_of_le hβ (mem_reProdIm.mp hs).1.1)).differentiableWithinAt
  · intro s _
    exact ((differentiableAt_id (x := s)).const_cpow
      (Or.inl (by exact_mod_cast hX.ne'))).differentiableWithinAt

/-- The actual smoothed Moebius sum after a finite contour shift.  The only
analytic premise is holomorphy of the actual reciprocal-zeta on this rectangle. -/
theorem moebiusSmoothedPerron_shift_rectangle {ν : ℝ → ℝ}
    (hν : ContDiff ℝ 1 ν) (hpos : ∀ x > 0, 0 ≤ ν x)
    (hsupp : support ν ⊆ Icc (1/2) 2)
    (hmass : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {β σ T : ℝ} (hβ : 0 < β) (hβσ : β ≤ σ)
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 ≤ T)
    (hz : HolomorphicOn regularizedInverseZeta (Icc β σ ×ℂ Icc (-T) T)) :
    moebiusSmoothedSum ν ε X =
      (1/(2*(Real.pi : ℂ)*I)) * (I * ∫ t in Iic (-T),
        moebiusSmoothedPerronIntegrand ν ε X (σ+t*I))
      - HIntegral' (moebiusSmoothedPerronIntegrand ν ε X) β σ (-T)
      + (1/(2*(Real.pi : ℂ)*I)) * VIntegral (moebiusSmoothedPerronIntegrand ν ε X) β (-T) T
      + HIntegral' (moebiusSmoothedPerronIntegrand ν ε X) β σ T
      + (1/(2*(Real.pi : ℂ)*I)) * (I * ∫ t in Ici T,
        moebiusSmoothedPerronIntegrand ν ε X (σ+t*I)) := by
  rw [moebiusSmoothedPerron hν hpos hsupp hmass hX hε hε1 hσ hσ2]
  exact verticalIntegralPrime_shift_rectangle hβσ hT
    (moebiusSmoothedPerronIntegrand_integrable hν hpos hsupp hmass hX hε hε1 hσ hσ2)
    (moebiusSmoothedPerronIntegrand_holomorphicOn hν hpos hsupp hmass hX hε hε1 hβ hz)

end GoldbachChowla
