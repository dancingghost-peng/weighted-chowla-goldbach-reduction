import GoldbachChowla.Analytic.SourceHighConductorDyadic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Elementary uniform logarithmic payments for the actual rectangular
source bounds. No distribution theorem or source BV premise occurs. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open scoped BigOperators
open BombieriVinogradov

namespace GoldbachChowla

theorem sourceBV_harmonic_le_log (N Q : ℕ) (hQ : Q ≤ N)
    (hL : 1 ≤ Real.log (N : ℝ)) :
    conductorHarmonicFactor Q ≤ 2 * Real.log N := by
  have hlogQ : Real.log (Q : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases h0 : Q = 0
    · simp only [h0, Nat.cast_zero, Real.log_zero]
      linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hQ)
  exact (conductorHarmonicFactor_le Q).trans (by linarith)

theorem sourceBV_qFactor_le_log (N Q : ℕ) (hN : 4 ≤ N) (hQ : Q ≤ N)
    (hL : 1 ≤ Real.log (N : ℝ)) :
    primitiveBilinearQFactor (4 * Q) ≤ 64 * Real.log N := by
  by_cases h0 : Q = 0
  · subst Q
    norm_num [primitiveBilinearQFactor]
    linarith
  have hQp : 0 < Q := Nat.pos_of_ne_zero h0
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hqr : (0 : ℝ) < (4 * Q : ℕ) := by exact_mod_cast (show 0 < 4 * Q by omega)
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hqN : ((4 * Q : ℕ) : ℝ) ≤ (N : ℝ)^2 := by
    push_cast
    have hh : (Q : ℝ) ≤ N := by exact_mod_cast hQ
    nlinarith
  have hlogq : Real.log ((4 * Q : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hh := Real.log_le_log hqr hqN
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hlogq0 : 0 ≤ Real.log ((4 * Q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * Q by omega))
  have hpow : Real.log (((4 * Q : ℕ) : ℝ)^2) = 2 * Real.log ((4 * Q : ℕ) : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have harg0 : 0 ≤ Real.log (((4 * Q : ℕ) : ℝ)^2) / Real.log 2 := by
    rw [hpow]
    positivity
  have hratio : Real.log (((4 * Q : ℕ) : ℝ)^2) / Real.log 2 ≤
      2 * Real.log (((4 * Q : ℕ) : ℝ)^2) := by
    apply (div_le_iff₀ hlog2).mpr
    rw [hpow]
    nlinarith
  have hceil := (Nat.ceil_lt_add_one harg0).le
  unfold primitiveBilinearQFactor
  rw [hpow] at hratio hceil ⊢
  linarith

theorem sourceBV_threshold_lower (N D : ℕ) (hL : 1 ≤ Real.log (N : ℝ)) :
    (Real.log N)^D / 2 ≤ (logConductorThreshold N D : ℝ) ∧
      0 < logConductorThreshold N D := by
  have hpow : 1 ≤ (Real.log (N : ℝ))^D := one_le_pow₀ hL
  have hh := Nat.div_two_lt_floor hpow
  have hp : (0 : ℝ) < (logConductorThreshold N D : ℝ) := by
    unfold logConductorThreshold
    linarith
  exact ⟨hh.le, by exact_mod_cast hp⟩

theorem sourceBV_kernelFactor_le_log (N M : ℕ) (B : ℝ)
    (hB : 1 ≤ B) (hN : 1 ≤ N) (hNM : N ≤ M)
    (hM : (M : ℝ) ≤ B * N) (hL : 1 ≤ Real.log (N : ℝ)) :
    (1 / 2 + (14 * Real.log M + 4) / Real.pi : ℝ) ≤
      (40 * (B + 1)) * Real.log N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hMp : (0 : ℝ) < M := by exact_mod_cast (hN.trans hNM)
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hlogM : Real.log (M : ℝ) ≤ Real.log B + Real.log N := by
    have hh := Real.log_le_log hMp hM
    rwa [Real.log_mul hBp.ne' hNp.ne'] at hh
  have hlogB : Real.log B ≤ B := (Real.log_le_sub_one_of_pos hBp).trans (by linarith)
  have hlogM0 : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN.trans hNM)
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hdiv : (14 * Real.log (M : ℝ) + 4) / Real.pi ≤ 14 * Real.log M + 4 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    exact le_mul_of_one_le_right (by positivity) hpi
  have hBL := mul_nonneg (show 0 ≤ B by linarith) (sub_nonneg.mpr hL)
  nlinarith only [hlogM, hlogB, hdiv, hBL, hL, hB]

theorem sourceBV_log_quotient_precision (N D p t : ℕ)
    (hL : 1 ≤ Real.log (N : ℝ)) (hD : p + t ≤ D) :
    (N : ℝ) * (Real.log N)^t / (Real.log N)^D ≤ N / (Real.log N)^p := by
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hp := pow_le_pow_right₀ hL hD
  rw [pow_add] at hp
  apply (div_le_div_iff₀ (pow_pos hLp D) (pow_pos hLp p)).mpr
  have hh := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith only [hh]

theorem sourceBV_sqrt_modulus_precision (N Q b p t : ℕ)
    (hL : 1 ≤ Real.log (N : ℝ)) (hb : p + t ≤ b)
    (hQ : (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^b) :
    Real.sqrt (N : ℝ) * Q * (Real.log N)^t ≤ N / (Real.log N)^p := by
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hQB := (le_div_iff₀ (pow_pos hLp b)).mp hQ
  have hpow := pow_le_pow_right₀ hL hb
  have hsmall : (Q : ℝ) * (Real.log N)^(p+t) ≤ Real.sqrt N :=
    (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q)).trans hQB
  apply (le_div_iff₀ (pow_pos hLp p)).mpr
  calc
    _ = Real.sqrt (N : ℝ) * ((Q : ℝ) * (Real.log N)^(p+t)) := by rw [pow_add]; ring
    _ ≤ Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)
    _ = N := Real.mul_self_sqrt (Nat.cast_nonneg N)

theorem sourceBV_power_saving_log_precision (σ : ℝ) (hσ : 0 < σ) (t p : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)^(1-σ) * (Real.log N)^t ≤ N / (Real.log N)^p := by
  have ho := (isLittleO_log_rpow_rpow_atTop ((p+t : ℕ) : ℝ) hσ).eventuallyLE
  have hnat := tendsto_natCast_atTop_atTop.eventually ho
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnat, hlog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with N hsmall hL hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hh : (Real.log (N : ℝ))^(p+t) ≤ (N : ℝ)^σ := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLp.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)] using hsmall
  apply (le_div_iff₀ (pow_pos hLp p)).mpr
  calc
    _ = (N : ℝ)^(1-σ) * (Real.log N)^(p+t) := by rw [pow_add]; ring
    _ ≤ (N : ℝ)^(1-σ) * (N : ℝ)^σ :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hNp.le _)
    _ = N := by rw [← Real.rpow_add hNp]; simp

end GoldbachChowla
