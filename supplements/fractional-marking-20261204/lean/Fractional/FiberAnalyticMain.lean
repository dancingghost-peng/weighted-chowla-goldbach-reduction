import Fractional.UniformDenominator
import Fractional.SieveLevelSchedule

/-! The uniform reciprocal main term at the actual floor sieve level. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.PublicSupplement.Fractional

theorem reciprocal_main_from_relative (S G X Y t eps : ℝ)
    (hS : 0 < S) (hG : 0 < G) (hX : 0 < X) (hY : 0 < Y)
    (ht : 0 ≤ t) (ht1 : t < 1) (heps : 0 < eps)
    (hrel : |2*S*G/Y^2-1| ≤ t)
    (hy : (1-t)*X/2 ≤ Y)
    (hscalar : 8 ≤ (8+eps)*(1-t)^3) :
    1/G ≤ (8+eps)*S/X^2 := by
  have hmt : 0 < 1-t := by linarith
  have hrel' : 1-t ≤ 2*S*G/Y^2 := by have hh := (abs_le.mp hrel).1; linarith
  have hm : (1-t)*Y^2 ≤ 2*S*G := (le_div_iff₀ (sq_pos_of_pos hY)).mp hrel'
  have hy2 : ((1-t)*X/2)^2 ≤ Y^2 :=
    pow_le_pow_left₀ (by positivity) hy 2
  have hh := mul_le_mul_of_nonneg_left hy2 hmt.le
  have hprod : (1-t)^3*X^2 ≤ 8*S*G := by nlinarith only [hh,hm]
  have hprod' := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8+eps by linarith)
  have hscalar' := mul_le_mul_of_nonneg_right hscalar (sq_nonneg X)
  apply (div_le_div_iff₀ hG (sq_pos_of_pos hX)).mpr
  nlinarith only [hprod', hscalar']

theorem reciprocal_main_tolerance (eps : ℝ) (heps : 0 < eps) :
    let t := eps/(6*(8+eps))
    0 < t ∧ t < 1 ∧ 8 ≤ (8+eps)*(1-t)^3 := by
  dsimp only
  let t := eps/(6*(8+eps))
  have hden : 0 < 6*(8+eps) := by positivity
  have ht : 0 < t := div_pos heps hden
  have hteq : 6*(8+eps)*t = eps := by dsimp [t]; field_simp
  have htle : t ≤ 1/6 := by
    dsimp [t]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hcube : 1-3*t ≤ (1-t)^3 := by
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3-t by linarith)]
  have hh := mul_le_mul_of_nonneg_left hcube (show 0 ≤ 8+eps by linarith)
  change 0 < t ∧ t < 1 ∧ 8 ≤ (8+eps)*(1-t)^3
  exact ⟨ht, by linarith, by nlinarith only [hh, hteq, heps]⟩

theorem affine_sieve_reciprocal_uniform {γ eps : ℝ} (hγ : 0 < γ) (heps : 0 < eps) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℝ, 0 < H →
      γ*Real.log N ≤ Real.log H → Real.log H ≤ Real.log N →
      1 ≤ affineSieveLevel N H ∧
      1/twoRootSelbergDenominator N (affineSieveLevel N H) ≤
        (8+eps)*singularSeries N/(Real.log H)^2 ∧
      (affineSieveLevel N H : ℝ)^2*
        (1+Real.log (affineSieveLevel N H))^10 ≤ 1024*H/(Real.log N)^6 := by
  let t := eps/(6*(8+eps))
  obtain ⟨ht,ht1,hscalar⟩ := reciprocal_main_tolerance eps heps
  change 0 < t at ht
  change t < 1 at ht1
  change 8 ≤ (8+eps)*(1-t)^3 at hscalar
  have hschedule := sieveLevel_uniform_log_schedule hγ
    (mul_pos (div_pos ht (by norm_num : (0 : ℝ) < 2)) hγ)
  have hden := twoRootSelbergDenominator_uniform_relative
    (show 0 < γ/4 by positivity) ht
  have hnlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hschedule,hden,hnlog.eventually_ge_atTop (max 1 (4/γ))]
    with N hs hd hLN
  intro hN H hH hlow hupp
  have hL : 1 ≤ Real.log N := (le_max_left _ _).trans hLN
  have hLp : 0 < Real.log N := by linarith
  obtain ⟨hR,hRlog,happrox⟩ := hs H hH hlow
  have hX : 0 < Real.log H := (mul_pos hγ hLp).trans_le hlow
  have hY : 0 < Real.log (affineSieveLevel N H) :=
    (mul_pos (show 0 < γ/4 by positivity) hLp).trans_le hRlog
  have hG : 0 < twoRootSelbergDenominator N (affineSieveLevel N H) :=
    lt_of_lt_of_le zero_lt_one (one_le_twoRootSelbergDenominator hN hR)
  have hloglow : (1-t)*Real.log H/2 ≤ Real.log (affineSieveLevel N H) := by
    have habs := (abs_le.mp happrox).1
    have hx := mul_le_mul_of_nonneg_left hlow (div_pos ht (by norm_num : (0 : ℝ) < 2)).le
    nlinarith only [habs,hx]
  have hmain := reciprocal_main_from_relative (singularSeries N)
    (twoRootSelbergDenominator N (affineSieveLevel N H)) (Real.log H)
    (Real.log (affineSieveLevel N H)) t eps (singularSeries_pos N) hG hX hY ht.le ht1 heps
    (hd hN _ hRlog) hloglow hscalar
  have hlogupper := sieveLevel_log_upper H (Real.log N) hH hL hR
  have herr := sieveLevel_error_budget H (Real.log N) hH.le hL hR
    (hlogupper.trans (by linarith))
  exact ⟨hR,hmain,herr⟩

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.affine_sieve_reciprocal_uniform
