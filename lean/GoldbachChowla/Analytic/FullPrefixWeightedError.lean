import GoldbachChowla.Analytic.FullSourcePrefixEnvelope
import GoldbachChowla.Analytic.DivisorWeightedError
import GoldbachChowla.Analytic.TruncatedTailError
import Mathlib.Tactic

/-! Elementary logarithmic bookkeeping for an explicitly supplied
ordinary average error. The actual source maximum is constructed, but
its required small average remains a hypothesis. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators

namespace GoldbachChowla

set_option maxHeartbeats 1000000 in
theorem divisorWeightedError_log_bound_of_average (N p : ℕ) (S : Finset ℕ)
    (E : ℕ → ℝ) (Cenv Cavg : ℝ) (hCenv : 0 ≤ Cenv) (hCavg : 0 ≤ Cavg)
    (hS : S ⊆ Finset.Icc 1 N) (hL : 1 ≤ Real.log (N : ℝ))
    (hE : ∀ q ∈ S, 0 ≤ E q)
    (hrow : ∀ q ∈ S, E q ≤ Cenv * N * Real.log N * (q.divisors.card : ℝ) / q)
    (havg : (∑ q ∈ S, E q) ≤ Cavg * N / (Real.log N) ^ (2 * p + 12)) :
    Real.log N * (∑ q ∈ S, (q.divisors.card : ℝ) * E q) ≤
      (16 * (Cenv + Cavg + 1)) * N / (Real.log N) ^ p := by
  let L : ℝ := Real.log (N : ℝ)
  let W : ℝ := ∑ q ∈ S, (q.divisors.card : ℝ) * E q
  let A : ℝ := ∑ q ∈ S, E q
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hA : 0 ≤ A := Finset.sum_nonneg hE
  have hW : 0 ≤ W := Finset.sum_nonneg (fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (hE q hq))
  have hM : 0 ≤ Cenv * (N : ℝ) * L := by positivity
  have hc := divisorWeightedError_square_le N S E (Cenv * N * L) hS hM hE hrow
  change W ^ 2 ≤ A * (Cenv * N * L) * (1 + L) ^ 8 at hc
  have hpoly : (1 + L) ^ 8 ≤ 256 * L ^ 8 := by
    calc
      _ ≤ (2 * L) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
      _ = _ := by rw [mul_pow]; norm_num
  have havgmul : A * L ^ (2 * p + 12) ≤ Cavg * N :=
    (le_div_iff₀ (pow_pos hLp _)).mp havg
  have hpowle : L ^ (2 * p + 11) ≤ L ^ (2 * p + 12) := by
    calc
      _ ≤ L ^ (2 * p + 11) * L :=
        le_mul_of_one_le_right (pow_nonneg hLp.le _) hL
      _ = _ := (pow_succ L (2 * p + 11)).symm
  have hpow : (L ^ p) ^ 2 * L ^ 2 * L * L ^ 8 = L ^ (2 * p + 11) := by
    rw [show 2 * p + 11 = p + p + 11 by omega, pow_add, pow_add]
    ring
  have hprod : Cenv * Cavg ≤ (Cenv + Cavg + 1) ^ 2 := by
    nlinarith [sq_nonneg Cenv, sq_nonneg Cavg, mul_nonneg hCenv hCavg]
  have hsq : (L ^ p * (L * W)) ^ 2 ≤
      (16 * (Cenv + Cavg + 1) * (N : ℝ)) ^ 2 := by
    calc
      _ = ((L ^ p) ^ 2 * L ^ 2) * W ^ 2 := by ring
      _ ≤ ((L ^ p) ^ 2 * L ^ 2) * (A * (Cenv * N * L) * (1 + L) ^ 8) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ ((L ^ p) ^ 2 * L ^ 2) * (A * (Cenv * N * L) * (256 * L ^ 8)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hpoly (mul_nonneg hA hM)
      _ = 256 * Cenv * N * (A * L ^ (2 * p + 11)) := by rw [← hpow]; ring
      _ ≤ 256 * Cenv * N * (A * L ^ (2 * p + 12)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowle hA) (by positivity)
      _ ≤ 256 * Cenv * N * (Cavg * N) :=
        mul_le_mul_of_nonneg_left havgmul (by positivity)
      _ = 256 * (Cenv * Cavg) * (N : ℝ) ^ 2 := by ring
      _ ≤ 256 * (Cenv + Cavg + 1) ^ 2 * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num))
          (sq_nonneg (N : ℝ))
      _ = _ := by ring
  have hleft : 0 ≤ L ^ p * (L * W) :=
    mul_nonneg (pow_nonneg hLp.le p) (mul_nonneg hLp.le hW)
  have hright : 0 ≤ 16 * (Cenv + Cavg + 1) * (N : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
      (add_nonneg (add_nonneg hCenv hCavg) zero_le_one)) (Nat.cast_nonneg N)
  have hscaled : L ^ p * (L * W) ≤ 16 * (Cenv + Cavg + 1) * (N : ℝ) :=
    (sq_le_sq₀ hleft hright).mp hsq
  change L * W ≤ (16 * (Cenv + Cavg + 1)) * N / L ^ p
  apply (le_div_iff₀ (pow_pos hLp p)).mpr
  calc
    (L * W) * L ^ p = L ^ p * (L * W) := mul_comm _ _
    _ ≤ _ := hscaled

theorem actualSource_fullPrefix_weighted_bound_of_average
    (s : Shell) (N p : ℕ) (S : Finset ℕ) (Cavg : ℝ) (hCavg : 0 ≤ Cavg)
    (hS : S ⊆ Finset.Icc 1 N) (hL : 1 ≤ Real.log (N : ℝ))
    (havg : (∑ q ∈ S, fullSourcePrefixMaxError (actualSource s) N q) ≤
      Cavg * N / (Real.log N) ^ (2 * p + 12)) :
    Real.log N * (∑ q ∈ S, (q.divisors.card : ℝ) *
      fullSourcePrefixMaxError (actualSource s) N q) ≤
        (16 * (fullSourceEnvelopeConstant + Cavg + 1)) * N / (Real.log N) ^ p := by
  apply divisorWeightedError_log_bound_of_average N p S
    (fun q => fullSourcePrefixMaxError (actualSource s) N q)
    fullSourceEnvelopeConstant Cavg fullSourceEnvelopeConstant_pos.le hCavg hS hL
    (fun q _ => fullSourcePrefixMaxError_nonneg _ _ _) _ havg
  intro q hq
  have hqrange := Finset.mem_Icc.mp (hS hq)
  exact actualSource_fullPrefixMaxError_le_divisor_envelope s N q hqrange.1 hqrange.2

theorem actualSource_fullPrefix_weighted_log_precision_of_average
    (s : Shell) (P : ℝ) (S : ℕ → Finset ℕ)
    (hS : ∀ᶠ N : ℕ in atTop, S N ⊆ Finset.Icc 1 N)
    (havg : ∃ Cavg : ℝ, 0 < Cavg ∧ ∀ᶠ N : ℕ in atTop, Even N →
      (∑ q ∈ S N, fullSourcePrefixMaxError (actualSource s) N q) ≤
        Cavg * N / (Real.log N) ^ (2 * Nat.ceil P + 12)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
      Real.log N * (∑ q ∈ S N, (q.divisors.card : ℝ) *
        fullSourcePrefixMaxError (actualSource s) N q) ≤ C * N / (Real.log N) ^ P := by
  obtain ⟨Cavg, hCavg, havg⟩ := havg
  let C : ℝ := 16 * (fullSourceEnvelopeConstant + Cavg + 1)
  have henv : 0 < fullSourceEnvelopeConstant := fullSourceEnvelopeConstant_pos
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hS, havg, hlog.eventually_ge_atTop 1] with N hSN havgN hL
  intro heven
  have hb := actualSource_fullPrefix_weighted_bound_of_average s N (Nat.ceil P) (S N)
    Cavg hCavg.le hSN hL (havgN heven)
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hp : (Real.log (N : ℝ)) ^ P ≤ (Real.log N) ^ (Nat.ceil P) := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil P)
  exact hb.trans (div_le_div_of_nonneg_left (mul_nonneg hC.le (Nat.cast_nonneg N))
    (Real.rpow_pos_of_pos hLp P) hp)

def unitFullSourcePrefixMaxError (F : Source) (N q : ℕ) : ℝ :=
  if q.Coprime N then fullSourcePrefixMaxError F N q else 0

theorem unitFullSourcePrefixMaxError_nonneg (F : Source) (N q : ℕ) :
    0 ≤ unitFullSourcePrefixMaxError F N q := by
  unfold unitFullSourcePrefixMaxError
  split_ifs
  · exact fullSourcePrefixMaxError_nonneg _ _ _
  · exact le_rfl

theorem actualSource_squareTruncatedTail_error_le_unit_fullPrefixMaxError
    (s : Shell) (K N B : ℕ) (hK : 0 < K) :
    |squareTruncatedTail (actualSource s) K N B -
      discreteTailMain (actualSource s) K N B| ≤
        Real.log N * ∑ q ∈ (Finset.Icc 1 (B ^ 2 * ((N - 1) / K))).filter
          (fun q => q.Coprime N),
          (q.divisors.card : ℝ) * fullSourcePrefixMaxError (actualSource s) N q := by
  have hbound := squareTruncatedTail_error_of_full_prefix_bounds (actualSource s)
    (actualSource_unitSupport s) K N B hK (unitFullSourcePrefixMaxError (actualSource s) N)
    (unitFullSourcePrefixMaxError_nonneg _ _) (by
      intro d hd b hb y hy
      have hbd := (Finset.mem_filter.mp hb).2
      have hcop := Nat.coprime_mul_iff_left.mp hbd
      have hmul : (b ^ 2 * d).Coprime N :=
        (Nat.Coprime.pow_left 2 hcop.1).mul_left hcop.2
      have hq : ((b ^ 2).lcm d).Coprime N :=
        Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul _ _) hmul
      rw [unitFullSourcePrefixMaxError, if_pos hq]
      exact abs_fullSourcePrefixDiscrepancy_le_max (actualSource s) N ((b ^ 2).lcm d) y hy)
  simpa only [unitFullSourcePrefixMaxError, Finset.sum_filter, mul_ite, mul_zero] using hbound

end GoldbachChowla
