import TypeIIDefects.LowProductReflection
import TypeIIDefects.LowProductCenter
import TypeIIDefects.LowProductPrimeCorrection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform payout of the complete actual low-product strip

The original finite source is reflected into its literal full-source center
and actual BV defect. The center is bounded using the proved signed arithmetic
coefficient cancellation and the retained shared-prime totient correction.
No target payout, support-count estimate, or model-center smallness is a premise.
The final theorem concerns the canonical complete quotient, not partial boxes.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace GoldbachChowla.TypeIIDefects

theorem lowProduct_inv_totient_row_identity (N p U V R : ℕ) (hp : p.Prime) :
    (∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then
      lowProductCoefficient U V r / ((p*r).totient : ℝ) else 0) =
    if p.Coprime N then
      (∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N),
        lowProductCoefficient U V r / (r.totient : ℝ)) / ((p-1 : ℕ) : ℝ) -
        lowProductSharedPrimeCoefficient N U V R p / ((p : ℝ)*(p-1 : ℕ))
    else 0 := by
  by_cases hpN : p.Coprime N
  · rw [ite_eq_left hpN]
    unfold lowProductSharedPrimeCoefficient
    simp only [Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
    by_cases hrN : r.Coprime N
    · have hpr : (p*r).Coprime N := Nat.coprime_mul_iff_left.mpr ⟨hpN, hrN⟩
      simp only [ite_eq_left hpr, ite_eq_left hrN]
      have hphi := lowProduct_inv_totient_prime_mul p r hp hrpos
      have hm := congrArg (fun z : ℝ => lowProductCoefficient U V r*z) hphi
      by_cases hprdiv : p ∣ r
      · have hboth : r.Coprime N ∧ p ∣ r := ⟨hrN, hprdiv⟩
        simp only [ite_eq_left hprdiv, ite_eq_left hboth] at hm ⊢
        calc
          _ = lowProductCoefficient U V r*(1/((p*r).totient : ℝ)) := by ring
          _ = _ := by rw [hm]; ring
      · have hboth : ¬ (r.Coprime N ∧ p ∣ r) := fun h => hprdiv h.2
        simp only [ite_eq_right hprdiv, ite_eq_right hboth] at hm ⊢
        calc
          _ = lowProductCoefficient U V r*(1/((p*r).totient : ℝ)) := by ring
          _ = _ := by rw [hm]; ring
    · have hnot : ¬ (p*r).Coprime N := fun h => hrN (Nat.coprime_mul_iff_left.mp h).2
      simp [hrN, hnot]
  · rw [ite_eq_right hpN]
    apply Finset.sum_eq_zero
    intro r hr
    have hnot : ¬ (p*r).Coprime N := fun h => hpN (Nat.coprime_mul_iff_left.mp h).1
    simp only [ite_eq_right hnot]

theorem lowProduct_actual_center_row_identity (s : Shell) (N p U V R : ℕ) (hp : p.Prime) :
    (∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then
      lowProductCoefficient U V r *
        actualWeightedProgressionCenter s N (p*r) (N-2*p) (lowProductLogWeight N p)
      else 0) =
    lowProductCenterNumerator s N p *
      (if p.Coprime N then
        (∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N),
          lowProductCoefficient U V r / (r.totient : ℝ)) / ((p-1 : ℕ) : ℝ) -
          lowProductSharedPrimeCoefficient N U V R p / ((p : ℝ)*(p-1 : ℕ))
      else 0) := by
  rw [← lowProduct_inv_totient_row_identity N p U V R hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  unfold actualWeightedProgressionCenter lowProductCenterNumerator
  split_ifs <;> ring

theorem lowProduct_actual_center_row_abs_le (s : Shell) (N p U V R : ℕ) (hp : p.Prime) :
    |∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then
      lowProductCoefficient U V r *
        actualWeightedProgressionCenter s N (p*r) (N-2*p) (lowProductLogWeight N p)
      else 0| ≤
    |lowProductCenterNumerator s N p| *
      (|∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N),
          lowProductCoefficient U V r / (r.totient : ℝ)| / ((p-1 : ℕ) : ℝ) +
        |lowProductSharedPrimeCoefficient N U V R p| / ((p : ℝ)*(p-1 : ℕ))) := by
  have hp1 : (0 : ℝ) < (p-1 : ℕ) := by exact_mod_cast (show 0 < p-1 by have := hp.two_le; omega)
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [lowProduct_actual_center_row_identity s N p U V R hp, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases hunit : p.Coprime N
  · rw [ite_eq_left hunit]
    calc
      _ ≤ |(∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N),
          lowProductCoefficient U V r / (r.totient : ℝ)) / ((p-1 : ℕ) : ℝ)| +
          |lowProductSharedPrimeCoefficient N U V R p / ((p : ℝ)*(p-1 : ℕ))| :=
        abs_sub _ _
      _ = _ := by rw [abs_div, abs_of_pos hp1, abs_div, abs_of_pos (mul_pos hpp hp1)]
  · rw [ite_eq_right hunit, abs_zero]
    positivity

#print axioms lowProduct_inv_totient_row_identity
#print axioms lowProduct_actual_center_row_identity
#print axioms lowProduct_actual_center_row_abs_le


theorem sum_outer_prime_main_weight_le (N : ℕ) (ps : Finset ℕ)
    (hrange : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ N) :
    (∑ p ∈ ps, Real.log (p : ℝ)/((p-1 : ℕ) : ℝ)) ≤
      Real.log N*(1+Real.log N) := by
  have hinj : Set.InjOn (fun p : ℕ => p-1) ps := by
    intro p hp q hq heq
    have hp2 := (hrange p hp).1
    have hq2 := (hrange q hq).1
    change p-1 = q-1 at heq
    omega
  have hsub : ps.image (fun p : ℕ => p-1) ⊆ Finset.Icc 1 N := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hp2,hpN⟩ := hrange p hp
    exact Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le _ _).trans hpN⟩
  have hsum : (∑ p ∈ ps, 1/((p-1 : ℕ) : ℝ)) ≤ 1+Real.log N := by
    calc
      _ = ∑ d ∈ ps.image (fun p : ℕ => p-1), 1/(d : ℝ) :=
        (Finset.sum_image hinj).symm
      _ ≤ ∑ d ∈ Finset.Icc 1 N, 1/(d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd hnot => by positivity)
      _ ≤ _ := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
          Rat.cast_natCast, one_div] using harmonic_le_one_add_log N
  calc
    _ ≤ ∑ p ∈ ps, Real.log N*(1/((p-1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp2,hpN⟩ := hrange p hp
      have hpR : (0 : ℝ)<p := by exact_mod_cast (by omega : 0<p)
      have hlog := Real.log_le_log hpR (by exact_mod_cast hpN : (p : ℝ)≤N)
      have hm : (0 : ℝ)≤(p-1 : ℕ) := Nat.cast_nonneg _
      exact (div_le_div_of_nonneg_right hlog hm).trans_eq (by ring)
    _ = Real.log N*∑ p ∈ ps, 1/((p-1 : ℕ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.log_natCast_nonneg N)

theorem sum_outer_prime_correction_weight_power_le (N : ℕ) (η : ℝ)
    (ps : Finset ℕ) (hX : 2 ≤ (N : ℝ)^η)
    (hrange : ∀ p ∈ ps, (N : ℝ)^η ≤ p ∧ p ≤ N) :
    (∑ p ∈ ps, Real.log (p : ℝ)/((p : ℝ)*((p-1 : ℕ) : ℝ))) ≤
      4*Real.log N/(N : ℝ)^η := by
  let X := (N : ℝ)^η
  let T := ⌈X⌉₊
  have hceil : X ≤ (T : ℝ) := Nat.le_ceil X
  have hT : 2 ≤ T := by
    have hh : (2 : ℝ)≤T := hX.trans hceil
    exact_mod_cast hh
  have hr : ∀ p ∈ ps, T ≤ p ∧ p ≤ N := by
    intro p hp
    exact ⟨Nat.ceil_le.mpr (hrange p hp).1, (hrange p hp).2⟩
  have hden : X/2 ≤ ((T-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤T), Nat.cast_one]
    dsimp only [X] at *
    linarith
  have hXp : 0<X := by dsimp [X]; linarith
  calc
    _ ≤ 2*Real.log N/((T-1 : ℕ) : ℝ) :=
      sum_outer_prime_correction_weight_le N T ps hT hr
    _ ≤ 2*Real.log N/(X/2) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hXp (by norm_num)) hden
    _ = _ := by dsimp only [X]; ring

theorem eventually_log_pow_le_fixed_power (η : ℝ) (hη : 0<η) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ))^k ≤ (N : ℝ)^η := by
  have hr : Tendsto (fun x : ℝ => (Real.log x)^k/x^η) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := η) hη).tendsto_div_nhds_zero
  have hlim := hr.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    eventually_ge_atTop (1 : ℕ)] with N hsmall hN
  have hNp : (0 : ℝ)<N := by exact_mod_cast (by omega : 0<N)
  exact (div_le_one (Real.rpow_pos_of_pos hNp η)).mp hsmall.le

#print axioms sum_outer_prime_main_weight_le
#print axioms sum_outer_prime_correction_weight_power_le
#print axioms eventually_log_pow_le_fixed_power


theorem lowProduct_center_scalar_rate (L X C K : ℝ) (A : ℕ)
    (hL : 1≤L) (hX : 0<X) (_hC : 0≤C) (hK : 0≤K)
    (hKB : K≤C/L^(A+4)) (hpow : L^(A+3)≤X) :
    K*L*(1+L)+Real.exp 1*L*(1+L)*(4*L/X) ≤
      (2*C+8*Real.exp 1)/L^A := by
  have hLp : 0<L := by linarith
  have hLne := hLp.ne'
  have hone : 1+L≤2*L := by linarith
  have hKC : K*L^(A+4)≤C := (le_div_iff₀ (pow_pos hLp _)).mp hKB
  have hKsmall : K*L^(A+2)≤C :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : A+2≤A+4)) hK).trans hKC
  have hmain : K*L*(1+L)≤2*C/L^A := by
    apply (le_div_iff₀ (pow_pos hLp A)).mpr
    calc
      _ ≤ K*L*(2*L)*L^A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hone (mul_nonneg hK hLp.le)) (pow_nonneg hLp.le _)
      _ = 2*(K*L^(A+2)) := by rw [pow_add]; ring
      _ ≤ 2*C := mul_le_mul_of_nonneg_left hKsmall (by norm_num)
  have hcorr : Real.exp 1*L*(1+L)*(4*L/X)≤8*Real.exp 1/L^A := by
    calc
      _ ≤ Real.exp 1*L*(2*L)*(4*L/X) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hone (by positivity)) (by positivity)
      _ = (8*Real.exp 1*L^3)/X := by ring
      _ ≤ 8*Real.exp 1/L^A := by
        apply (div_le_div_iff₀ hX (pow_pos hLp _)).mpr
        calc
          _ = (8*Real.exp 1)*L^(A+3) := by rw [pow_add]; ring
          _ ≤ (8*Real.exp 1)*X := mul_le_mul_of_nonneg_left hpow (by positivity)
  exact (add_le_add hmain hcorr).trans_eq (by ring)


theorem actualLowProgressionCenterSum_abs_le_arithmetic (s : Shell)
    (N U V R : ℕ) (ps : Finset ℕ) (hN : 1<N) (hRN : R≤N)
    (hps : ∀ p∈ps, p.Prime ∧ p≤N) :
    |actualLowProgressionCenterSum s N U V R ps| ≤
      (N * actualSourceHeight / Real.log (2 : ℝ)) *
        (|lowProductCenterCoefficient N U V R| *
          (∑ p∈ps, Real.log (p : ℝ)/((p-1 : ℕ) : ℝ)) +
        (Real.exp 1*Real.log N*(1+Real.log N)) *
          (∑ p∈ps, Real.log (p : ℝ)/((p : ℝ)*((p-1 : ℕ) : ℝ)))) := by
  have hL : 0<Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hLne := hL.ne'
  have hH := actualSourceHeight_nonneg
  have htwo : 0<Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let B : ℝ := N*actualSourceHeight/Real.log (2 : ℝ)
  let J : ℝ := Real.exp 1*Real.log N*(1+Real.log N)
  have hB : 0≤B := by dsimp [B]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hterm : ∀ p∈ps,
      |(Real.log (p : ℝ)/Real.log N) *
        (∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then lowProductCoefficient U V r *
          actualWeightedProgressionCenter s N (p*r) (N-2*p) (lowProductLogWeight N p)
        else 0)| ≤ B *
          (|lowProductCenterCoefficient N U V R| *(Real.log (p : ℝ)/((p-1 : ℕ) : ℝ)) +
          J*(Real.log (p : ℝ)/((p : ℝ)*((p-1 : ℕ) : ℝ)))) := by
    intro p hpMem
    have hp := (hps p hpMem).1
    have houter : 0≤Real.log (p : ℝ)/Real.log N :=
      div_nonneg (Real.log_natCast_nonneg p) hL.le
    have hrow := lowProduct_actual_center_row_abs_le s N p U V R hp
    change |∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then lowProductCoefficient U V r *
          actualWeightedProgressionCenter s N (p*r) (N-2*p) (lowProductLogWeight N p)
        else 0| ≤ |lowProductCenterNumerator s N p| *
        (|lowProductCenterCoefficient N U V R| /((p-1 : ℕ) : ℝ) +
          |lowProductSharedPrimeCoefficient N U V R p| /((p : ℝ)*((p-1 : ℕ) : ℝ))) at hrow
    have hcoef :
        |lowProductCenterCoefficient N U V R| /((p-1 : ℕ) : ℝ) +
          |lowProductSharedPrimeCoefficient N U V R p| /((p : ℝ)*((p-1 : ℕ) : ℝ)) ≤
        |lowProductCenterCoefficient N U V R| /((p-1 : ℕ) : ℝ) +
          J/((p : ℝ)*((p-1 : ℕ) : ℝ)) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (lowProductSharedPrimeCoefficient_abs_le N U V R p hRN)
        (show 0≤(p : ℝ)*((p-1 : ℕ) : ℝ) by positivity))
    have hrowB := hrow.trans (mul_le_mul
      (lowProductCenterNumerator_abs_le s N p hp.pos) hcoef (by positivity) (by positivity))
    rw [abs_mul, abs_of_nonneg houter]
    calc
      _ ≤ (Real.log (p : ℝ)/Real.log N) *
          ((N : ℝ)*(Real.log N*actualSourceHeight/Real.log (2 : ℝ)) *
          (|lowProductCenterCoefficient N U V R| /((p-1 : ℕ) : ℝ) +
          J/((p : ℝ)*((p-1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hrowB houter
      _ = _ := by dsimp [B]; field_simp [hLne]
  unfold actualLowProgressionCenterSum
  calc
    _ ≤ ∑ p∈ps, |(Real.log (p : ℝ)/Real.log N) *
        (∑ r ∈ Finset.Icc 1 R, if (p*r).Coprime N then lowProductCoefficient U V r *
          actualWeightedProgressionCenter s N (p*r) (N-2*p) (lowProductLogWeight N p)
        else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p∈ps, B *
        (|lowProductCenterCoefficient N U V R| *(Real.log (p : ℝ)/((p-1 : ℕ) : ℝ)) +
        J*(Real.log (p : ℝ)/((p : ℝ)*((p-1 : ℕ) : ℝ)))) := Finset.sum_le_sum hterm
    _ = _ := by simp only [B,J,Finset.mul_sum,Finset.sum_add_distrib,mul_add]

theorem actualLowProgressionCenterSum_log_precision (s : Shell)
    (δ η : ℝ) (hδ : 0<δ) (hη : 0<η) (A : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ U V R : ℕ, ∀ ps : Finset ℕ, R≤N → (N : ℝ)^δ≤U →
        (∀ p∈ps, p.Prime ∧ (N : ℝ)^η≤p ∧ p≤N) →
        |actualLowProgressionCenterSum s N U V R ps| ≤ C*N/(Real.log N)^A := by
  obtain ⟨Ck,hCk,hK⟩ := lowProductCenterCoefficient_log_precision δ hδ (A+4)
  let D : ℝ := actualSourceHeight/Real.log (2 : ℝ)
  have hD : 0≤D := div_nonneg actualSourceHeight_nonneg (Real.log_pos (by norm_num)).le
  have hloginf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowerinf : Tendsto (fun N : ℕ => (N : ℝ)^η) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  refine ⟨1+D*(2*Ck+8*Real.exp 1), by positivity, ?_⟩
  filter_upwards [hK,hloginf.eventually_ge_atTop 1,hpowerinf.eventually_ge_atTop 2,
    eventually_log_pow_le_fixed_power η hη (A+3), eventually_ge_atTop (2 : ℕ)]
    with N hKN hLone hXtwo hpow hNtwo
  intro heven U V R ps hRN hU hps
  have hN : 1<N := by omega
  have hL : 0<Real.log (N : ℝ) := by linarith
  have hX : 0<(N : ℝ)^η := by linarith
  have hkr := hKN heven U V R hRN hU
  have hm := sum_outer_prime_main_weight_le N ps
    (fun p hp => ⟨(hps p hp).1.two_le,(hps p hp).2.2⟩)
  have hc := sum_outer_prime_correction_weight_power_le N η ps hXtwo
    (fun p hp => ⟨(hps p hp).2.1,(hps p hp).2.2⟩)
  have hf := actualLowProgressionCenterSum_abs_le_arithmetic s N U V R ps hN hRN
    (fun p hp => ⟨(hps p hp).1,(hps p hp).2.2⟩)
  have hB : 0≤(N : ℝ)*actualSourceHeight/Real.log (2 : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) actualSourceHeight_nonneg)
      (Real.log_pos (by norm_num)).le
  have hJ : 0≤Real.exp 1*Real.log N*(1+Real.log N) := by positivity
  have hs := lowProduct_center_scalar_rate (Real.log N) ((N : ℝ)^η) Ck
    |lowProductCenterCoefficient N U V R| A hLone hX hCk.le (abs_nonneg _) hkr hpow
  calc
    _ ≤ (N*actualSourceHeight/Real.log (2 : ℝ)) *
        (|lowProductCenterCoefficient N U V R| *(Real.log N*(1+Real.log N)) +
        (Real.exp 1*Real.log N*(1+Real.log N))*(4*Real.log N/(N : ℝ)^η)) :=
      hf.trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hc hJ)) hB)
    _ = (N*actualSourceHeight/Real.log (2 : ℝ)) *
        (|lowProductCenterCoefficient N U V R| *Real.log N*(1+Real.log N) +
        (Real.exp 1*Real.log N*(1+Real.log N))*(4*Real.log N/(N : ℝ)^η)) := by ring
    _ ≤ (N*actualSourceHeight/Real.log (2 : ℝ))*((2*Ck+8*Real.exp 1)/(Real.log N)^A) :=
      mul_le_mul_of_nonneg_left hs hB
    _ = (D*(2*Ck+8*Real.exp 1))*N/(Real.log N)^A := by dsimp [D]; ring
    _ ≤ (1+D*(2*Ck+8*Real.exp 1))*N/(Real.log N)^A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))
        (pow_nonneg hL.le A)

#print axioms actualLowProgressionCenterSum_abs_le_arithmetic
#print axioms actualLowProgressionCenterSum_log_precision


/-- A genuine payout for the complete original low-product quotient.
All smallness inputs are proved above or by the old actual-source BV theorem.
The remaining premises specify fixed-power cutoffs and finite arithmetic ranges. -/
theorem actualLowCompleteQuotientBox_log_precision (s : Shell)
    (δ η : ℝ) (hδ : 0<δ) (hη : 0<η) (A : ℕ) :
    ∃ b : ℝ, 0≤b ∧ ∃ C : ℝ, 0<C ∧
      ∀ᶠ N : ℕ in atTop, Even N →
        ∀ U V R Q : ℕ, ∀ ps : Finset ℕ,
          1≤V → 1≤R → R≤N → (N : ℝ)^δ≤U →
          (Q : ℝ)≤Real.sqrt N/(Real.log N)^b →
          (∀ p∈ps, p.Prime ∧ (N : ℝ)^η≤p ∧ p≤N) →
          (∀ p∈ps, p*R≤Q) → (∀ p∈ps, 2*p<N) →
          |actualLowCompleteQuotientBox s N U V R ps|≤C*N/(Real.log N)^A := by
  obtain ⟨Cc,hCc,hcenter⟩ := actualLowProgressionCenterSum_log_precision s δ η hδ hη A
  obtain ⟨b,hb,Cb,hCb,hBV⟩ := actualLowProgressionDefectSum_log_precision s A
  have hloginf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨b,hb,Cc+Cb,add_pos hCc hCb,?_⟩
  filter_upwards [hcenter,hBV,hloginf.eventually_ge_atTop 1,eventually_ge_atTop (2 : ℕ)]
    with N hcent hBVN hLone hNtwo
  intro heven U V R Q ps _hV hRone hRN hU hQ hps hPR hpN
  have hN : 1<N := by omega
  have hQN : Q≤N := sourceGlobalGrid_bv_range_le_target N Q b hb (by omega) hLone hQ
  have hpsQ : ps⊆Finset.Icc 1 Q := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(hps p hp).1.pos,
      (Nat.le_mul_of_pos_right p (by omega : 0<R)).trans (hPR p hp)⟩
  have hRp : ∀ p∈ps, R≤N/p := by
    intro p hp
    apply (Nat.le_div_iff_mul_le (hps p hp).1.pos).mpr
    simpa only [Nat.mul_comm] using (hPR p hp).trans hQN
  have hct := hcent heven U V R ps hRN hU hps
  have hdt := hBVN heven U V R Q ps hQ hpsQ hPR hpN
  rw [actualLowCompleteQuotientBox_eq_center_add_defect s N U V R ps
    (fun p hp => (hps p hp).1.pos) hRp]
  calc
    _ ≤ |actualLowProgressionCenterSum s N U V R ps|+
        |actualLowProgressionDefectSum s N U V R ps| := abs_add_le _ _
    _ ≤ Cc*N/(Real.log N)^A+Cb*N/(Real.log N)^A := add_le_add hct hdt
    _ = _ := by ring

#print axioms actualLowCompleteQuotientBox_log_precision

end GoldbachChowla.TypeIIDefects









