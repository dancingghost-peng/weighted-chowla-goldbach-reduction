import GoldbachChowla.Analytic.SourceFiniteFactorFormula
import GoldbachChowla.Analytic.PrimeFactorCardBound
import GoldbachChowla.Source.SquareCorrectionAsymptotics

/-! Uniform cost of a further unit projection on the actual rough source.
Every deleted nonzero term is a multiple of a large prime divisor of the
auxiliary modulus; the count uses actual integer divisibility. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Asymptotics
open Filter Asymptotics

namespace GoldbachChowla

def sourceNonunitSet (s : Shell) (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => actualSource s N n ≠ 0 ∧ ¬ n.Coprime q)

theorem sourceNonunitSet_subset_multiples (s : Shell) (N q K : ℕ) (hq : q ≠ 0)
    (hK : (K : ℝ)^16 ≤ s.left*N) :
    sourceNonunitSet s N q ⊆ (q.primeFactors.filter (fun p => K ≤ p)).biUnion
      (fun p => (Finset.Icc 1 N).filter (fun n => p ∣ n)) := by
  intro n hn
  obtain ⟨hnrange,hF,hnq⟩ := Finset.mem_filter.mp hn
  obtain ⟨p,hp,hpn,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnq
  have hrough := actualSource_nonzero_rough s N n hF p hp hpn
  have hJ := (actualSource_support s N n hF).1
  have hkpn : (K : ℝ)^16 ≤ (p : ℝ)^16 :=
    hK.trans (hJ.1.le.trans (by exact_mod_cast hrough))
  have hkp : K ≤ p := by
    exact_mod_cast (pow_le_pow_iff_left₀ (Nat.cast_nonneg K)
      (Nat.cast_nonneg p) (by decide : 16 ≠ 0)).mp hkpn
  exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpq,hq⟩,hkp⟩,
    Finset.mem_filter.mpr ⟨hnrange,hpn⟩⟩

theorem positive_multiples_card (N p : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => p ∣ n)).card = N/p := by
  have hset : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [hset,Nat.Ioc_filter_dvd_card_eq_div]

theorem sourceNonunitSet_card_le (s : Shell) (N q K : ℕ) (hq : q ≠ 0) (hKpos : 0 < K)
    (hK : (K : ℝ)^16 ≤ s.left*N) :
    ((sourceNonunitSet s N q).card : ℝ) ≤ (q.primeFactors.card : ℝ)*((N : ℝ)/K) := by
  let P := q.primeFactors.filter (fun p => K ≤ p)
  have hc : (sourceNonunitSet s N q).card ≤ ∑ p ∈ P, N/p := by
    calc
      _ ≤ (P.biUnion (fun p => (Finset.Icc 1 N).filter (fun n => p ∣ n))).card :=
        Finset.card_le_card (sourceNonunitSet_subset_multiples s N q K hq hK)
      _ ≤ ∑ p ∈ P, ((Finset.Icc 1 N).filter (fun n => p ∣ n)).card := Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl (fun p _ => positive_multiples_card N p)
  have hcr : ((sourceNonunitSet s N q).card : ℝ) ≤ ∑ p ∈ P, ((N/p : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  calc
    _ ≤ _ := hcr
    _ ≤ ∑ _p ∈ P, (N : ℝ)/K := by
      apply Finset.sum_le_sum
      intro p hp
      have hkp : (K : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact (Nat.cast_div_le (m := N) (n := p)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hKr hkp)
    _ = (P.card : ℝ)*((N : ℝ)/K) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun p => K ≤ p) q.primeFactors))
      (by positivity)

def sourceNonunitMass (s : Shell) (N q : ℕ) : ℝ :=
  ∑ n ∈ sourceNonunitSet s N q, |actualSource s N n|

theorem sourceNonunitMass_le (s : Shell) (N q K : ℕ) (hq : q ≠ 0) (hKpos : 0 < K)
    (hK : (K : ℝ)^16 ≤ s.left*N) :
    sourceNonunitMass s N q ≤ ((16/5 : ℝ)*2^16)*Real.log N*
      (q.primeFactors.card : ℝ)*((N : ℝ)/K) := by
  have hC : 0 ≤ ((16/5 : ℝ)*2^16)*Real.log N := by positivity
  calc
    _ ≤ ∑ _n ∈ sourceNonunitSet s N q, ((16/5 : ℝ)*2^16)*Real.log N := by
      apply Finset.sum_le_sum
      intro n hn
      have hnrange := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hlog : Real.log (n : ℝ) ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast (show 0 < n from hnrange.1)) (by exact_mod_cast hnrange.2)
      have hbound := (actualSource_abs_le_uniform s N n).trans
        (mul_le_mul_of_nonneg_right hlog (by norm_num : (0 : ℝ) ≤ (16/5)*2^16))
      simpa only [mul_comm] using hbound
    _ = ((16/5 : ℝ)*2^16)*Real.log N*((sourceNonunitSet s N q).card : ℝ) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ ((16/5 : ℝ)*2^16)*Real.log N*((q.primeFactors.card : ℝ)*((N : ℝ)/K)) :=
      mul_le_mul_of_nonneg_left (sourceNonunitSet_card_le s N q K hq hKpos hK) hC
    _ = _ := by ring

theorem eventually_sourceProjection_root_quotient_le (s : Shell) :
    ∀ᶠ N : ℕ in atTop, 0 < squareCorrectionCutoff s N ∧
      (N : ℝ)/(squareCorrectionCutoff s N : ℝ) ≤
        (2/s.left^(1/16 : ℝ))*(N : ℝ)^(15/16 : ℝ) := by
  filter_upwards [eventually_squareCorrectionCutoff_lower s,
    eventually_ge_atTop (1 : ℕ)] with N hK hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 < s.left^(1/16 : ℝ) := Real.rpow_pos_of_pos s.left_pos _
  have hKr : (0 : ℝ) < squareCorrectionCutoff s N := by exact_mod_cast hK.1
  have hlo := hK.2
  rw [Real.mul_rpow s.left_pos.le hNr.le] at hlo
  have hjoin : (N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1/16 : ℝ) = N := by
    rw [← Real.rpow_add hNr]
    norm_num
  have hscale : (2/s.left^(1/16 : ℝ))*(N : ℝ)^(15/16 : ℝ)*
      (s.left^(1/16 : ℝ)*(N : ℝ)^(1/16 : ℝ)/2) = N := by
    calc
      _ = (N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1/16 : ℝ) := by field_simp
      _ = _ := hjoin
  have hmul := mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ (2/s.left^(1/16 : ℝ))*(N : ℝ)^(15/16 : ℝ) by positivity)
  rw [hscale] at hmul
  exact ⟨hK.1,(div_le_iff₀ hKr).mpr hmul⟩

theorem sourceNonunitMass_power_bound (s : Shell) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N →
      sourceNonunitMass s N q ≤ C*(N : ℝ)^(15/16 : ℝ)*(Real.log N)^2 := by
  let A : ℝ := (16/5 : ℝ)*2^16
  let D : ℝ := 2/s.left^(1/16 : ℝ)
  have hA : 0 < A := by norm_num [A]
  have hD : 0 < D := div_pos (by norm_num) (Real.rpow_pos_of_pos s.left_pos _)
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨A*D/Real.log 2,by positivity,?_⟩
  filter_upwards [eventually_sourceProjection_root_quotient_le s,
    eventually_ge_atTop (1 : ℕ)] with N hK hN
  intro q hqpos hqN
  have hq : q ≠ 0 := hqpos.ne'
  have hlog : Real.log (q : ℝ) ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hqN)
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log N/Real.log 2 :=
    (primeFactors_card_le_log hq).trans (div_le_div_of_nonneg_right hlog htwo.le)
  have hbase := sourceNonunitMass_le s N q (squareCorrectionCutoff s N) hq hK.1
    (squareCorrectionCutoff_power s N)
  calc
    _ ≤ A*Real.log N*(q.primeFactors.card : ℝ)*
        ((N : ℝ)/(squareCorrectionCutoff s N : ℝ)) := hbase
    _ ≤ A*Real.log N*(Real.log N/Real.log 2)*
        (D*(N : ℝ)^(15/16 : ℝ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hcard (by positivity)
      · exact hK.2
      · positivity
      · positivity
    _ = _ := by ring

theorem sourceNonunitMass_log_precision (s : Shell) (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N →
      sourceNonunitMass s N q ≤ C*N/(Real.log N)^P := by
  obtain ⟨C,hC,hpower⟩ := sourceNonunitMass_power_bound s
  have hlo : (fun X : ℝ => (Real.log X)^(P+2)) =o[atTop]
      (fun X : ℝ => X^(1/16 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (P+2) (by norm_num)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [hpower,tendsto_natCast_atTop_atTop.eventually hlo.eventuallyLE,
    hlog.eventually_ge_atTop 1,eventually_ge_atTop (1 : ℕ)] with N hp hb hL hN
  intro q hq hqN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hNr.le _)] at hb
  have hjoin : (N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1/16 : ℝ) = N := by
    rw [← Real.rpow_add hNr]
    norm_num
  have hlogprod : (Real.log (N : ℝ))^2*(Real.log N)^P = (Real.log N)^(P+2) := by
    rw [← Real.rpow_ofNat _ 2,← Real.rpow_add hLp]
    congr 1
    ring
  apply (hp q hq hqN).trans
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hLp P)).mpr
  calc
    (C*(N : ℝ)^(15/16 : ℝ)*(Real.log N)^2)*(Real.log N)^P =
        C*(N : ℝ)^(15/16 : ℝ)*(Real.log N)^(P+2) := by rw [← hlogprod]; ring
    _ ≤ C*(N : ℝ)^(15/16 : ℝ)*(N : ℝ)^(1/16 : ℝ) := by gcongr
    _ = C*N := by rw [mul_assoc,hjoin]

end GoldbachChowla
