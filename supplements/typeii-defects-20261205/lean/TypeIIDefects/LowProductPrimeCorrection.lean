import TypeIIDefects.LowProductBV
import GoldbachChowla.Analytic.TotientSummatory
import GoldbachChowla.Analytic.ReciprocalSquares
import Mathlib.Tactic

/-! Elementary bounds for the shared outer-prime correction. These retain
the actual signed coefficient beta; no center cancellation is assumed. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.TypeIIDefects

def lowProductCenterNumerator (s : Shell) (N p : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (N-2*p), actualSource s N n * lowProductLogWeight N p n

theorem actualSource_abs_le_log_height (s : Shell) (N n : ℕ) :
    |actualSource s N n| ≤ Real.log N * actualSourceHeight := by
  by_cases hr : n ∈ Finset.Ico 1 N
  · exact actualSource_abs_le_uniform_log_target s N n hr
  · rw [actualSource_eq_zero_outside_range s N n hr, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg N) actualSourceHeight_nonneg

theorem lowProductCenterNumerator_abs_le (s : Shell) (N p : ℕ) (hp : 0 < p) :
    |lowProductCenterNumerator s N p| ≤
      N * (Real.log N * actualSourceHeight / Real.log (2 : ℝ)) := by
  have hL2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hB : 0 ≤ Real.log N * actualSourceHeight / Real.log (2 : ℝ) := by
    exact div_nonneg (mul_nonneg (Real.log_natCast_nonneg N) actualSourceHeight_nonneg) hL2.le
  have hterm : ∀ n ∈ Finset.Icc 1 (N-2*p),
      |actualSource s N n * lowProductLogWeight N p n| ≤
        Real.log N * actualSourceHeight / Real.log (2 : ℝ) := by
    intro n hn
    obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
    have hpn : 2*p ≤ N-n := by omega
    rw [abs_mul, abs_of_nonneg (lowProductLogWeight_nonneg N p n)]
    exact (mul_le_mul (actualSource_abs_le_log_height s N n)
      (lowProductLogWeight_le N p n hp hpn) (lowProductLogWeight_nonneg N p n)
      (mul_nonneg (Real.log_natCast_nonneg N) actualSourceHeight_nonneg)).trans_eq (by ring)
  unfold lowProductCenterNumerator
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (N-2*p), |actualSource s N n * lowProductLogWeight N p n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 (N-2*p), Real.log N * actualSourceHeight / Real.log (2 : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (N-2*p : ℕ) * (Real.log N * actualSourceHeight / Real.log (2 : ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N (2*p)) hB

def lowProductSharedPrimeCoefficient (N U V R p : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 R).filter (fun r => r.Coprime N ∧ p ∣ r),
    lowProductCoefficient U V r / (r.totient : ℝ)

theorem lowProductSharedPrimeCoefficient_abs_le (N U V R p : ℕ) (hRN : R ≤ N) :
    |lowProductSharedPrimeCoefficient N U V R p| ≤
      Real.exp 1 * Real.log N * (1+Real.log N) := by
  let S := (Finset.Icc 1 R).filter (fun r => r.Coprime N ∧ p ∣ r)
  have hsub : S ⊆ Finset.Icc 1 N := by
    intro r hr
    obtain ⟨hrange, _⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrange).1,
      (Finset.mem_Icc.mp hrange).2.trans hRN⟩
  have hterm : ∀ r ∈ S, |lowProductCoefficient U V r / (r.totient : ℝ)| ≤
      Real.log N * (1/(r.totient : ℝ)) := by
    intro r hr
    have hrN := Finset.mem_Icc.mp (hsub hr)
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hlog : Real.log (r : ℝ) ≤ Real.log N :=
      Real.log_le_log hrpos (by exact_mod_cast hrN.2)
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (r.totient : ℝ) by positivity)]
    exact (div_le_div_of_nonneg_right ((lowProductCoefficient_abs_le_log U V r).trans hlog)
      (Nat.cast_nonneg r.totient)).trans_eq (by ring)
  calc
    _ ≤ ∑ r ∈ S, |lowProductCoefficient U V r / (r.totient : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S, Real.log N * (1/(r.totient : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ r ∈ Finset.Icc 1 N, Real.log N * (1/(r.totient : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro r hr hnot
      exact mul_nonneg (Real.log_natCast_nonneg N) (by positivity)
    _ = Real.log N * ∑ r ∈ Finset.Icc 1 N, 1/(r.totient : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Real.log N * (Real.exp 1 * (1+Real.log N)) :=
      mul_le_mul_of_nonneg_left (paper_sum_reciprocal_totient_le_exp_one N)
        (Real.log_natCast_nonneg N)
    _ = _ := by ring

theorem sum_inverse_square_of_lower (I : Finset ℕ) (K : ℕ) (hK : 0 < K)
    (hlower : ∀ n ∈ I, K ≤ n) :
    (∑ n ∈ I, 1/(n : ℝ)^2) ≤ 2/(K : ℝ) := by
  let J := I.image (fun n => n-K)
  have hinj : Set.InjOn (fun n : ℕ => n-K) I := by
    intro a ha b hb hab
    have hKa := hlower a ha
    have hKb := hlower b hb
    change a-K = b-K at hab
    omega
  have hs : Summable (fun n : ℕ => 1/((n+K : ℕ) : ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ)<2)).comp_injective
      (fun a b h => Nat.add_right_cancel h)
  calc
    _ = ∑ n ∈ J, 1/((n+K : ℕ) : ℝ)^2 := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Nat.sub_add_cancel (hlower n hn)]
    _ ≤ ∑' n : ℕ, 1/((n+K : ℕ) : ℝ)^2 :=
      hs.sum_le_tsum J (fun _ _ => by positivity)
    _ ≤ _ := paper_inverse_square_tail_le_two_div K hK

theorem sum_outer_prime_correction_weight_le (N T : ℕ) (ps : Finset ℕ)
    (hT : 2 ≤ T) (hrange : ∀ p ∈ ps, T ≤ p ∧ p ≤ N) :
    (∑ p ∈ ps, Real.log (p : ℝ) / ((p : ℝ) * (p-1 : ℕ))) ≤
      2 * Real.log N / ((T-1 : ℕ) : ℝ) := by
  have hpredlower : ∀ q ∈ ps.image (fun p => p-1), T-1 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have := (hrange p hp).1
    omega
  have hinj : Set.InjOn (fun p : ℕ => p-1) ps := by
    intro p hp q hq heq
    have hpT := (hrange p hp).1
    have hqT := (hrange q hq).1
    change p-1 = q-1 at heq
    omega
  have htail : (∑ p ∈ ps, 1/((p-1 : ℕ) : ℝ)^2) ≤ 2/((T-1 : ℕ) : ℝ) := by
    calc
      _ = ∑ q ∈ ps.image (fun p : ℕ => (p-1 : ℕ)), 1/(q : ℝ)^2 :=
        (Finset.sum_image hinj).symm
      _ ≤ _ := sum_inverse_square_of_lower _ (T-1) (by omega) hpredlower
  calc
    _ ≤ ∑ p ∈ ps, Real.log N * (1/((p-1 : ℕ) : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpT, hpN⟩ := hrange p hp
      have hpm : (0 : ℝ) < (p-1 : ℕ) := by exact_mod_cast (by omega : 0 < p-1)
      have hpp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hlog := Real.log_le_log hpp (by exact_mod_cast hpN : (p : ℝ) ≤ N)
      have hden : ((p-1 : ℕ) : ℝ)^2 ≤ (p : ℝ)*(p-1 : ℕ) := by
        have hp_le : ((p-1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
        nlinarith
      calc
        _ ≤ Real.log N / ((p : ℝ)*(p-1 : ℕ)) :=
          div_le_div_of_nonneg_right hlog (mul_pos hpp hpm).le
        _ ≤ Real.log N / ((p-1 : ℕ) : ℝ)^2 :=
          div_le_div_of_nonneg_left (Real.log_natCast_nonneg N) (sq_pos_of_pos hpm) hden
        _ = _ := by ring
    _ = Real.log N * ∑ p ∈ ps, 1/((p-1 : ℕ) : ℝ)^2 := by rw [Finset.mul_sum]
    _ ≤ Real.log N * (2/((T-1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left htail (Real.log_natCast_nonneg N)
    _ = _ := by ring

#print axioms lowProductSharedPrimeCoefficient_abs_le
#print axioms sum_outer_prime_correction_weight_le

end GoldbachChowla.TypeIIDefects
