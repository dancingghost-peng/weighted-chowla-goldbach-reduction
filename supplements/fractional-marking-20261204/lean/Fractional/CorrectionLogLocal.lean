import Fractional.CorrectionSummability

/-! Explicit, genuine local first logarithmic moments of the two-root
correction. Ordinary primes have summable O(log p/p²) excess and the
finite primes dividing N contribute O(log p/p). -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

def twoRootLocalLogSum (N p : ℕ) : ℝ :=
  (|twoRootEulerC1 N p|+2*|twoRootEulerC2 N p|+3*|twoRootEulerC3 N p|)*Real.log p

theorem twoRootLocalLogSum_nonneg (N p : ℕ) : 0≤twoRootLocalLogSum N p := by
  unfold twoRootLocalLogSum
  positivity

theorem twoRootCorrection_log_local_hasSum (N : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun e : ℕ => |twoRootCorrectionAF N (p^e)| * Real.log ((p^e : ℕ) : ℝ))
      (twoRootLocalLogSum N p) := by
  have hs : HasSum (fun e : ℕ =>
      |twoRootCorrectionAF N (p^e)| * Real.log ((p^e : ℕ) : ℝ))
      (∑ e∈Finset.range 4, |twoRootCorrectionAF N (p^e)| * Real.log ((p^e : ℕ) : ℝ)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro e he
    have he4 : 4≤e := by simpa only [Finset.mem_range,not_lt] using he
    rw [show e=(e-4)+4 by omega,twoRootCorrectionAF_prime_pow_add_four N hp]
    simp
  convert hs using 1
  simp [Finset.sum_range_succ,twoRootCorrectionAF_prime N hp,
    twoRootCorrectionAF_prime_square N hp,twoRootCorrectionAF_prime_cube N hp,
    twoRootLocalLogSum,Real.log_pow]
  <;> ring

theorem twoRootLocalAbsoluteSum_bad {N p : ℕ} (hp : p.Prime) (hd : p∣N) :
    twoRootLocalAbsoluteSum N p≤(1+1/(p : ℝ))^2 := by
  have hp2 : (2 : ℝ)≤p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ)<p := by linarith
  have hp10 : 0<(p : ℝ)-1 := by linarith
  obtain ⟨hc1,hc2,hc3⟩ := twoRootEuler_coefficients_of_dvd hd hp
  unfold twoRootLocalAbsoluteSum
  rw [hc1,hc2,hc3]
  have hc1neg : 2-(p : ℝ)≤0 := by linarith
  have hc2pos : 0<(p : ℝ)+1 := by linarith
  simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_of_pos hp0,abs_of_pos hp10,
    abs_of_nonpos hc1neg,abs_of_pos hc2pos,abs_one]
  have he : 1+(-(2-(p : ℝ)))/((p : ℝ)*((p : ℝ)-1))+
      ((p : ℝ)+1)/((p : ℝ)^2*((p : ℝ)-1))+
      1/((p : ℝ)^2*((p : ℝ)-1)) =
        1+1/(p : ℝ)+2/((p : ℝ)^2*((p : ℝ)-1)) := by
    field_simp
    <;> ring
  rw [he]
  have hterm : 2/((p : ℝ)^2*((p : ℝ)-1))≤2/(p : ℝ)^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp0)
    nlinarith [sq_nonneg (p : ℝ)]
  have hrecip : 1/(p : ℝ)^2≤1/(p : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) hp0
    nlinarith
  simp only [div_eq_mul_inv,one_mul] at hterm hrecip ⊢
  rw [← inv_pow] at hterm hrecip
  nlinarith only [hterm,hrecip]

theorem twoRootLocalLogSum_good {N p : ℕ} (hN : Even N)
    (hp : p.Prime) (hd : ¬p∣N) :
    twoRootLocalLogSum N p≤40*Real.log p/(p : ℝ)^2 := by
  have hpne : p≠2 := fun he => hd (he ▸ hN.two_dvd)
  have hp3 : (3 : ℝ)≤p := by
    have hh : 3≤p := by have hx := hp.two_le; omega
    exact_mod_cast hh
  have hp0 : (0 : ℝ)<p := by linarith
  have hp20 : 0<(p : ℝ)-2 := by linarith
  obtain ⟨hc1,hc2,hc3⟩ := twoRootEuler_coefficients_of_not_dvd hN hd hp
  unfold twoRootLocalLogSum
  rw [hc1,hc2,hc3]
  have hc2pos : 0<3*(p : ℝ)+2 := by linarith
  simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_of_pos hp0,abs_of_pos hp20,
    abs_of_pos hc2pos,show |(4 : ℝ)|=4 by norm_num,show |(2 : ℝ)|=2 by norm_num]
  have he : 4/((p : ℝ)*((p : ℝ)-2))+
      2*((3*(p : ℝ)+2)/((p : ℝ)^2*((p : ℝ)-2)))+
      3*(2/((p : ℝ)^2*((p : ℝ)-2))) =
        ((10*(p : ℝ)+10)/((p : ℝ)-2))/(p : ℝ)^2 := by
    field_simp
    ring
  rw [he]
  have hh : (10*(p : ℝ)+10)/((p : ℝ)-2)≤40 := by
    apply (div_le_iff₀ hp20).mpr
    linarith
  have hh' := div_le_div_of_nonneg_right hh (sq_nonneg (p : ℝ))
  have hmul := mul_le_mul_of_nonneg_right hh' (Real.log_natCast_nonneg p)
  simpa only [div_mul_eq_mul_div,mul_comm 40] using hmul

theorem twoRootLocalLogSum_bad {N p : ℕ} (hp : p.Prime) (hd : p∣N) :
    twoRootLocalLogSum N p≤5*(Real.log p/(p : ℝ)) := by
  have hp2 : (2 : ℝ)≤p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ)<p := by linarith
  have hp10 : 0<(p : ℝ)-1 := by linarith
  obtain ⟨hc1,hc2,hc3⟩ := twoRootEuler_coefficients_of_dvd hd hp
  unfold twoRootLocalLogSum
  rw [hc1,hc2,hc3]
  have hc1neg : 2-(p : ℝ)≤0 := by linarith
  have hc2pos : 0<(p : ℝ)+1 := by linarith
  simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_of_pos hp0,abs_of_pos hp10,
    abs_of_nonpos hc1neg,abs_of_pos hc2pos,abs_one]
  have he : (-(2-(p : ℝ)))/((p : ℝ)*((p : ℝ)-1))+
      2*(((p : ℝ)+1)/((p : ℝ)^2*((p : ℝ)-1)))+
      3*(1/((p : ℝ)^2*((p : ℝ)-1))) =
        ((p : ℝ)^2+5)/((p : ℝ)^2*((p : ℝ)-1)) := by
    field_simp
    ring
  rw [he]
  have hh : ((p : ℝ)^2+5)/((p : ℝ)^2*((p : ℝ)-1))≤5/(p : ℝ) := by
    apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hp0) hp10) hp0).mpr
    have ha : 0≤(p : ℝ)-2 := by linarith
    have hb : 0≤(p : ℝ)*(p : ℝ)-4 := by nlinarith
    nlinarith [mul_nonneg ha hb]
  have hh' := mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg p)
  convert hh' using 1 <;> ring

def twoRootLogMajorant (n : ℕ) : ℝ := 40*Real.log n/(n : ℝ)^2

theorem twoRootLogMajorant_nonneg (n : ℕ) : 0≤twoRootLogMajorant n := by
  unfold twoRootLogMajorant
  positivity

theorem twoRootLogMajorant_summable : Summable twoRootLogMajorant := by
  have hs : Summable (fun n : ℕ => 80*(n : ℝ)^(-(3 : ℝ)/2)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3 : ℝ)/2 < -1)).mul_left 80
  apply Summable.of_nonneg_of_le twoRootLogMajorant_nonneg _ hs
  intro n
  by_cases hn : n=0
  · simp [hn,twoRootLogMajorant]
  have hn0 : (0 : ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh := Real.log_natCast_le_rpow_div n (by norm_num : (0 : ℝ)<1/2)
  have hh' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ)≤40)) (sq_nonneg (n : ℝ))
  apply hh'.trans_eq
  calc
    40*((n : ℝ)^((1 : ℝ)/2)/(1/2))/(n : ℝ)^2 =
        80*((n : ℝ)^((1 : ℝ)/2)/(n : ℝ)^(2 : ℝ)) := by norm_num; ring
    _ = 80*(n : ℝ)^((1 : ℝ)/2-2) := by rw [Real.rpow_sub hn0]
    _ = _ := by norm_num

end GoldbachChowla.PublicSupplement.Fractional
