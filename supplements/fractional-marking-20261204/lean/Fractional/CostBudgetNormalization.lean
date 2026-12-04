import Fractional.PrimeReciprocal
import GoldbachChowla.Analytic.SingularSeriesPositive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The literal outer sieve error is negligible relative to the native
scale, using the actual positive singular series and shell length. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem native_sieve_error_eventually_le (s : Shell) {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop,
      256*(N : ℝ)/(Real.log N)^5 ≤ eta*(mainScale s N/Real.log N) := by
  let sb : ℝ := 2*primeEulerProduct
  let c : ℝ := s.right-s.left
  have hsb : 0 < sb := mul_pos (by norm_num) primeEulerProduct_pos
  have hc : 0 < c := sub_pos.mpr s.left_lt_right
  have hbc : 0 < sb*c := mul_pos hsb hc
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog4 : Tendsto (fun N : ℕ => (Real.log (N : ℝ))^4) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) (by norm_num : 4 ≠ 0)).comp hnlog
  have hlim : Tendsto (fun N : ℕ => (256/(sb*c))/(Real.log N)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog4
  filter_upwards [hlim.eventually (gt_mem_nhds heta),
    hnlog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with N hsmall hL hN
  have hN0 : 0 < N := by omega
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have hLne : Real.log (N : ℝ) ≠ 0 := hLp.ne'
  have hM : 0 ≤ mainScale s N/Real.log N :=
    div_nonneg (mainScale_pos s hN0).le hLp.le
  have hMlow : sb*c*(N : ℝ) ≤ mainScale s N := by
    have hh := mul_le_mul_of_nonneg_right (singularSeries_ge_base N)
      (shellLength_pos s hN0).le
    simpa only [sb,c,mainScale,shellLength,mul_assoc] using hh
  calc
    _ = (256/(sb*c))*(sb*c*(N : ℝ))/(Real.log N)^5 := by field_simp
    _ ≤ (256/(sb*c))*mainScale s N/(Real.log N)^5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMlow (by positivity))
        (pow_nonneg hLp.le 5)
    _ = ((256/(sb*c))/(Real.log N)^4)*(mainScale s N/Real.log N) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le hM

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.native_sieve_error_eventually_le
