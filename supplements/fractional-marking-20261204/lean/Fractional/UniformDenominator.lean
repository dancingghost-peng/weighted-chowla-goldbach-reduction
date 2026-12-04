import Fractional.CorrectionMomentBounds
import Fractional.MomentCompletion
import Fractional.UniformSingular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The uniform asymptotic for the actual two-root Selberg denominator.
The relative error is controlled for every R with log R >= delta log N.
No average over N, or denominator asymptotic hypothesis, is used. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem denominator_relative_error_from_moments {N R : ℕ} {C D : ℝ}
    (hN0 : N≠0) (hN : Even N) (hR : 1≤R)
    (hL : 1≤Real.log R) (ht : 1≤Real.log (Real.log N))
    (hC : 0<C) (hD : 0<D)
    (hM0 : correctionAbsoluteMass N≤C*(Real.log (Real.log N))^2)
    (hM1 : correctionLogMass N≤C*(Real.log (Real.log N))^3)
    (hS : singularSeries N≤D*(Real.log (Real.log N))^3) :
    |2*singularSeries N*twoRootSelbergDenominator N R/(Real.log R)^2-1|≤
      8*C*D*(Real.log (Real.log N))^6/Real.log R := by
  let L := Real.log (R : ℝ)
  let t := Real.log (Real.log (N : ℝ))
  have hLp : 0<L := by dsimp [L]; linarith
  have htp : 0<t := by dsimp [t]; linarith
  have hSp := singularSeries_pos N
  have hlog := (twoRootCorrection_log_summable_bound N hN0 hN).1
  have herr := twoRootSelbergDenominator_moment_error N R hN0 hN hR hlog
  have hpow : t^2≤t^3 := pow_le_pow_right₀ ht (by omega)
  have hM0' : correctionAbsoluteMass N≤C*t^3 :=
    hM0.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hM0nonneg : 0≤correctionAbsoluteMass N := tsum_nonneg (fun d => abs_nonneg _)
  have hM1nonneg : 0≤correctionLogMass N :=
    tsum_nonneg (fun d => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _))
  have hmass : (2*L+1)*correctionAbsoluteMass N+L*correctionLogMass N≤4*C*L*t^3 := by
    have hm0 := mul_le_mul_of_nonneg_left hM0' (show 0≤2*L+1 by linarith)
    have hm1 := mul_le_mul_of_nonneg_left hM1 hLp.le
    have hcoef := mul_le_mul_of_nonneg_right (show 2*L+1≤3*L by dsimp [L]; linarith)
      (show 0≤C*t^3 by positivity)
    dsimp [L,t] at *
    nlinarith only [hm0,hm1,hcoef]
  have hscale : 0<2*singularSeries N/L^2 := by positivity
  have heq : 2*singularSeries N*twoRootSelbergDenominator N R/L^2-1=
      (twoRootSelbergDenominator N R-L^2/2*(singularSeries N)⁻¹)*
        (2*singularSeries N/L^2) := by
    field_simp [hLp.ne',hSp.ne']
  change |2*singularSeries N*twoRootSelbergDenominator N R/L^2-1|≤8*C*D*t^6/L
  rw [heq,abs_mul,abs_of_pos hscale]
  calc
    _ ≤(4*C*L*t^3)*(2*singularSeries N/L^2) :=
      mul_le_mul_of_nonneg_right (herr.trans hmass) hscale.le
    _ =8*C*t^3*singularSeries N/L := by field_simp; ring
    _ ≤8*C*t^3*(D*t^3)/L := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS (by positivity)) hLp.le
    _ =_ := by ring

theorem loglog_six_div_log_tendsto :
    Tendsto (fun N : ℕ => (Real.log (Real.log N))^6/Real.log N) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (Real.log x)^6/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_ofNat,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (s:=1) (by norm_num)).tendsto_div_nhds_zero
  exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Uniform in every even target and all sufficiently long sieve levels.
In particular it applies to any fixed power range N^delta_1 <= R <= N^delta_2. -/
theorem twoRootSelbergDenominator_uniform_relative {δ ε : ℝ}
    (hδ : 0<δ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ R : ℕ,
      δ*Real.log N≤Real.log R →
      |2*singularSeries N*twoRootSelbergDenominator N R/(Real.log R)^2-1|≤ε := by
  obtain ⟨C,hC,hMom⟩ := twoRootCorrection_uniform_moments
  obtain ⟨D,hD,hSing⟩ := singularSeries_uniform_loglog_cube
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hnll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hnlog
  have hlim : Tendsto (fun N : ℕ => (8*C*D/δ)*
      ((Real.log (Real.log N))^6/Real.log N)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul loglog_six_div_log_tendsto
  filter_upwards [eventually_ge_atTop (2 : ℕ),hnlog.eventually_ge_atTop (max 2 (1/δ)),
    hnll.eventually_ge_atTop 1,hlim.eventually (gt_mem_nhds hε)] with N hN2 hLN hll hsmall
  intro hN R hRN
  have hN0 : N≠0 := by omega
  have hlogN2 : 2≤Real.log N := (le_max_left _ _).trans hLN
  have hlogNp : 0<Real.log (N : ℝ) := by linarith
  have hδL : 1≤δ*Real.log N := by
    have hh := (le_max_right 2 (1/δ)).trans hLN
    exact (div_le_iff₀ hδ).mp hh |>.trans_eq (by ring)
  have hRlog : 1≤Real.log (R : ℝ) := hδL.trans hRN
  have hR : 1≤R := by
    by_contra h
    have hz : R=0 := by omega
    simp only [hz,Nat.cast_zero,Real.log_zero] at hRlog
    linarith
  obtain ⟨hm0,hm1⟩ := hMom N hN0 hN hlogN2 hll
  have herr := denominator_relative_error_from_moments hN0 hN hR hRlog hll hC hD
    hm0 hm1 (hSing N hN0 hlogN2)
  apply herr.trans
  calc
    _ ≤8*C*D*(Real.log (Real.log N))^6/(δ*Real.log N) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hlogNp) hRN
    _ =(8*C*D/δ)*((Real.log (Real.log N))^6/Real.log N) := by ring
    _ ≤ε := hsmall.le

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.twoRootSelbergDenominator_uniform_relative
