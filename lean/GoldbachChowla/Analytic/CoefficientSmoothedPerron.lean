import GoldbachChowla.Analytic.SmoothedPerronKernel

/-
The Perron sum/integral and Mellin inversion arguments are adapted from the
Apache-2.0 vendored ErdosStraus/BombieriVinogradov sources, derived from
 goldbach-lean commit 9d4c3a4, Copyright 2026 UyNewNas. The coefficients here
are general absolutely convergent Dirichlet coefficients. Actual Moebius
instances are supplied separately, without an analytic-input structure.
-/
set_option autoImplicit false
noncomputable section
open Set Function Filter Complex Real MeasureTheory

namespace GoldbachChowla

local notation "𝓜" => mellin

theorem coefficient_norm_div_summable (f : ℕ → ℂ) (hf0 : f 0 = 0) (σ : ℝ)
    (hfsum : LSeriesSummable f (σ : ℂ)) :
    Summable (fun n : ℕ => ‖f n‖/(n : ℝ)^σ) := by
  apply hfsum.norm.congr
  intro n
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0 <;> simp [hn,hf0]

noncomputable def coefficientSmoothedSum (f : ℕ → ℂ) (ν : ℝ → ℝ) (ε X : ℝ) : ℂ :=
  ∑' n : ℕ, f n * Smooth1 ν ε (n / X)

noncomputable def coefficientSmoothedPerronIntegrand
    (f : ℕ → ℂ) (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) : ℂ :=
  LSeries f s * mellin (fun x => (Smooth1 ν ε x : ℂ)) s * (X : ℂ)^s

set_option backward.isDefEq.respectTransparency false in
theorem coefficientSmoothedPerron_tsum_integral
    (f : ℕ → ℂ) (hf0 : f 0 = 0) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1/2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {σ : ℝ} (σ_pos : 0 < σ) (σ_le : σ ≤ 2)
    (hfsum : LSeriesSummable f (σ : ℂ)) :
    ∫ t : ℝ, ∑' n : ℕ, f n/(n : ℂ)^(σ+t*I) *
      mellin (fun x => (Smooth1 ν ε x : ℂ)) (σ+t*I) * (X : ℂ)^(σ+t*I) =
    ∑' n : ℕ, ∫ t : ℝ, f n/(n : ℂ)^(σ+t*I) *
      mellin (fun x => (Smooth1 ν ε x : ℂ)) (σ+t*I) * (X : ℂ)^(σ+t*I) := by
  have cont_mellin_smooth : Continuous fun a : ℝ ↦
      𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re})
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
        νpos mass_one hz).continuousAt
    · fun_prop
    · simp only [mapsTo_univ_iff, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]
      linarith
  have norm_nat_cpow_vertical : ∀ a : ℝ, ∀ n : ℕ,
      ‖(n : ℂ) ^ ((σ : ℂ) + a * I)‖₊ = n ^ σ := by
    intro a n
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, ne_eq]
      linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero,
      Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := n) (by linarith)]
    norm_cast
  -- The absolute bound factors as `∑ₙ ‖f(n)‖ / n^σ` times `∫ |𝓜(Smooth1 ν ε)(σ + it)| dt`.
  rw [MeasureTheory.integral_tsum]
  · have X_ne : X ≠ 0 := ne_of_gt X_pos
    intro n
    by_cases hn : n = 0
    · simpa [hn, hf0] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      fun_prop (disch := simp [hn, X_ne])
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, norm_nat_cpow_vertical]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro n
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top
    · rw [WithTop.lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      exact coefficient_norm_div_summable f hf0 σ hfsum
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact smoothedMellin_integrable_vertical diffν νpos suppν mass_one
        εpos ε_lt_one σ_pos σ_le |>.hasFiniteIntegral

set_option backward.isDefEq.respectTransparency false in
theorem coefficientSmoothedPerron
    (f : ℕ → ℂ) (hf0 : f 0 = 0) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : support ν ⊆ Icc (1/2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x/x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {σ : ℝ} (σ_pos : 0 < σ) (σ_le : σ ≤ 2)
    (hfsum : LSeriesSummable f (σ : ℂ)) :
    coefficientSmoothedSum f ν ε X =
      VerticalIntegral' (coefficientSmoothedPerronIntegrand f ν ε X) σ := by
  symm
  dsimp [coefficientSmoothedSum, coefficientSmoothedPerronIntegrand,
    VerticalIntegral', VerticalIntegral]
  calc
    _ = 1 / (2 * π * I) * (I * ∫ t : ℝ, ∑' n : ℕ,
        f n / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            (X : ℂ) ^ (σ + t * I)) := by
      congr
      ext t
      rw [LSeries_def₀ hf0, ← tsum_mul_right, ← tsum_mul_right]
    _ = 1 / (2 * π * I) * (I * ∑' n : ℕ, ∫ t : ℝ,
        f n / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            (X : ℂ) ^ (σ + t * I)) := by
      congr 2
      exact coefficientSmoothedPerron_tsum_integral f hf0 diffν νpos suppν mass_one
        X_pos εpos ε_lt_one σ_pos σ_le hfsum
    _ = 1 / (2 * π * I) * (I * ∑' n : ℕ, f n *
        ∫ t : ℝ, 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
          (X / (n : ℂ)) ^ (σ + t * I)) := by
      field_simp
      congr 1
      ext n
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      ext t
      by_cases hn : n = 0
      · simp [hn, hf0]
      rw [mul_div_assoc, mul_assoc]
      congr 1
      rw [(div_eq_iff (by simp [hn])).mpr]
      · have hmul := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ))
          (r := σ + I * t) (div_nonneg X_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        push_cast at hmul ⊢
        rw [← hmul, div_mul_cancel₀]
        simp [hn]
    _ = 1 / (2 * π) * (∑' n : ℕ, f n *
        ∫ t : ℝ, 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
          (X / (n : ℂ)) ^ (σ + t * I)) := by
      rw [← mul_assoc]
      congr 1
      field_simp
    _ = ∑' n : ℕ, f n *
        (1 / (2 * π) * ∫ t : ℝ,
          𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            (X / (n : ℂ)) ^ (σ + t * I)) := by
      simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
    _ = ∑' n : ℕ, f n *
        (1 / (2 * π) * ∫ t : ℝ,
          𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) *
            ((n : ℂ) / X) ^ (-(σ + t * I))) := by
      have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
      have hninv (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
      have him (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
        simp [Complex.log_im, arg_eq_zero_iff,
          div_nonneg (Nat.cast_nonneg _) X_pos.le]
      have hpow (n : ℕ) (t : ℝ) :
          ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
            (((n : ℂ) / X) ^ (-1 : ℂ)) ^ (σ + t * I) := by
        rw [cpow_mul] <;> rw [him n] <;> simp [Real.pi_pos, Real.pi_nonneg]
      simp_rw [ht, hpow, hninv]
    _ = _ := by
      congr 1
      ext n
      by_cases hn : n = 0
      · simp [hn, hf0]
      have n_pos : 0 < n := Nat.pos_of_ne_zero hn
      congr 1
      have h := mellinInv_mellin_eq σ
        (f := fun x ↦ (Smooth1 ν ε x : ℂ)) (x := n / X) ?_ ?_ ?_ ?_
      · beta_reduce at h
        dsimp [mellinInv, VerticalIntegral] at h
        convert! h using 4
        · norm_cast
        · rw [mul_comm]
          norm_cast
      · exact div_pos (by exact_mod_cast n_pos) X_pos
      · apply Smooth1MellinConvergent diffν suppν ⟨εpos, ε_lt_one⟩ νpos mass_one
        simp only [ofReal_re]
        linarith
      · dsimp [VerticalIntegrable]
        exact smoothedMellin_integrable_vertical diffν νpos suppν mass_one
          εpos ε_lt_one σ_pos σ_le
      · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
        exact Smooth1ContinuousAt diffν νpos suppν εpos (by positivity)

end GoldbachChowla
