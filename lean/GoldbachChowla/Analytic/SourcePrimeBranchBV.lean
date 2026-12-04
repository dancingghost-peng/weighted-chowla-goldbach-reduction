import GoldbachChowla.Analytic.PrimeSmallModuli
import GoldbachChowla.Analytic.PrimeFactorCardBound
import GoldbachChowla.Analytic.SourceFiniteGridEnvelope
import GoldbachChowla.Analytic.SourceGlobalGridBVTransfer
import GoldbachChowla.Analytic.SourceBVLogBounds

/-! Ordinary prime indicators with the original target-unit mask, centered
at their actual unit sample.  Classical prime BV is the proved input; the
change of center and the finitely many primes dividing the target are
paid explicitly.  No new prime-distribution hypothesis is introduced. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

def sourcePrimeIndicator : Source := fun _ n => if n.Prime then 1 else 0

def sourceUnitPrimeIndicator : Source := fun N n => if n.Prime ∧ n.Coprime N then 1 else 0

def sourcePrimeNonunitIndicator : Source := fun M n => if n.Prime ∧ ¬ n.Coprime M then 1 else 0

theorem sourcePrimeNonunitIndicator_sum_abs_le (M : ℕ) (hM : M ≠ 0) (S : Finset ℕ) :
    |∑ n ∈ S, sourcePrimeNonunitIndicator M n| ≤ (M.primeFactors.card : ℝ) := by
  have hnonneg : 0 ≤ ∑ n ∈ S, sourcePrimeNonunitIndicator M n := by
    apply Finset.sum_nonneg
    intro n _
    unfold sourcePrimeNonunitIndicator
    split_ifs <;> norm_num
  rw [abs_of_nonneg hnonneg]
  unfold sourcePrimeNonunitIndicator
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_, hprime, hcop⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_iff_not_coprime.mpr hcop, hM⟩

theorem sourcePrimeIndicator_unit_split (N q : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, sourcePrimeIndicator N n) =
      (∑ n ∈ S.filter (fun n => n.Coprime q), sourcePrimeIndicator N n) +
        ∑ n ∈ S, sourcePrimeNonunitIndicator q n := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> by_cases hc : n.Coprime q <;>
    simp [sourcePrimeIndicator, sourcePrimeNonunitIndicator, hp, hc]

theorem sourcePrimeIndicator_progression_eq_count (N q y : ℕ) (hy : y ≤ N) :
    fullSourceProgressionPrefix sourcePrimeIndicator N q y =
      (primeProgressionPrefixCount y q N : ℝ) := by
  have hset : ((Finset.Icc 1 y).filter (fun n => q ∣ N - n)).filter Nat.Prime =
      (Finset.range (y + 1)).filter (fun n => n.Prime ∧ Nat.ModEq q n N) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hn1, hny⟩, hdiv⟩, hp⟩
      exact ⟨by omega, hp, (Nat.modEq_iff_dvd' (hny.trans hy)).mpr hdiv⟩
    · rintro ⟨hny, hp, hmod⟩
      have hnN : n ≤ N := (Nat.le_of_lt_succ hny).trans hy
      exact ⟨⟨⟨hp.one_lt.le, by omega⟩, (Nat.modEq_iff_dvd' hnN).mp hmod⟩, hp⟩
  unfold fullSourceProgressionPrefix sourcePrimeIndicator primeProgressionPrefixCount
  rw [Finset.sum_boole, hset]

theorem sourcePrimeIndicator_total_eq_count_one (N y : ℕ) (hy : y ≤ N) :
    (∑ n ∈ Finset.Icc 1 y, sourcePrimeIndicator N n) =
      (primeProgressionPrefixCount y 1 N : ℝ) := by
  have hh := sourcePrimeIndicator_progression_eq_count N 1 y hy
  simpa only [fullSourceProgressionPrefix, Nat.one_dvd, Finset.filter_true]
    using hh

theorem sourcePrimeIndicator_prefix_discrepancy_eq (N q y : ℕ) (hy : y ≤ N) :
    unitSampleSourcePrefixDiscrepancy sourcePrimeIndicator N q y =
      ((primeProgressionPrefixCount y q N : ℝ) - primeLogIntegral y / (q.totient : ℝ)) +
        ((primeLogIntegral y - (primeProgressionPrefixCount y 1 N : ℝ)) +
          (∑ n ∈ Finset.Icc 1 y, sourcePrimeNonunitIndicator q n)) / (q.totient : ℝ) := by
  have hsplit := sourcePrimeIndicator_unit_split N q (Finset.Icc 1 y)
  rw [sourcePrimeIndicator_total_eq_count_one N y hy] at hsplit
  unfold unitSampleSourcePrefixDiscrepancy
  rw [sourcePrimeIndicator_progression_eq_count N q y hy]
  linear_combination (1 / (q.totient : ℝ)) * hsplit

theorem sourcePrimeIndicator_prefixMax_le_classical (N q : ℕ)
    (hq : 0 < q) (hc : q.Coprime N) :
    unitSampleSourcePrefixMaxError sourcePrimeIndicator N q ≤
      BombieriVinogradov.primeAPPrefixMaxError N q +
        (BombieriVinogradov.primeAPPrefixMaxError N 1 + (q.primeFactors.card : ℝ)) /
          (q.totient : ℝ) := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  have hAP := primePrefix_error_le_classical N y q hq hc hy
  have hOne : |primeLogIntegral y - (primeProgressionPrefixCount y 1 N : ℝ)| ≤
      BombieriVinogradov.primeAPPrefixMaxError N 1 := by
    have hh := primePrefix_error_le_classical N y 1 (by norm_num) (by simp) hy
    simpa only [Nat.totient_one, Nat.cast_one, div_one, abs_sub_comm] using hh
  rw [sourcePrimeIndicator_prefix_discrepancy_eq N q y hy]
  apply (abs_add_le _ _).trans
  have hphiAbs : |(q.totient : ℝ)| = (q.totient : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, hphiAbs]
  exact add_le_add hAP (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hOne
      (sourcePrimeNonunitIndicator_sum_abs_le q (by omega) (Finset.Icc 1 y))))
    (Nat.cast_nonneg q.totient))

theorem sourcePrimeNonunitIndicator_prefixMax_le (N q : ℕ) (hN : N ≠ 0) :
    unitSampleSourcePrefixMaxError sourcePrimeNonunitIndicator N q ≤
      (N.primeFactors.card : ℝ) * (1 + 1 / (q.totient : ℝ)) := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y _
  unfold unitSampleSourcePrefixDiscrepancy fullSourceProgressionPrefix
  apply (abs_sub _ _).trans
  have hphiAbs : |(q.totient : ℝ)| = (q.totient : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_div, hphiAbs]
  have hAP := sourcePrimeNonunitIndicator_sum_abs_le N hN
    ((Finset.Icc 1 y).filter (fun n => q ∣ N - n))
  have hUnit := sourcePrimeNonunitIndicator_sum_abs_le N hN
    ((Finset.Icc 1 y).filter (fun n => n.Coprime q))
  exact (add_le_add hAP (div_le_div_of_nonneg_right hUnit
    (Nat.cast_nonneg q.totient))).trans_eq (by ring)

theorem sourceUnitPrimeIndicator_eq_sub :
    sourceUnitPrimeIndicator = fun N n => sourcePrimeIndicator N n - sourcePrimeNonunitIndicator N n := by
  funext N n
  by_cases hp : n.Prime <;> by_cases hc : n.Coprime N <;>
    simp [sourceUnitPrimeIndicator, sourcePrimeIndicator, sourcePrimeNonunitIndicator, hp, hc]

theorem sourceUnitPrimeIndicator_prefixMax_le (N q : ℕ) (hN : N ≠ 0)
    (hq : 0 < q) (hc : q.Coprime N) :
    unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q ≤
      BombieriVinogradov.primeAPPrefixMaxError N q +
        (BombieriVinogradov.primeAPPrefixMaxError N 1 + (q.primeFactors.card : ℝ)) /
          (q.totient : ℝ) +
        (N.primeFactors.card : ℝ) * (1 + 1 / (q.totient : ℝ)) := by
  apply unitSampleSourcePrefixMaxError_le_of_prefix_bound
  intro y hy
  rw [sourceUnitPrimeIndicator_eq_sub, unitSampleSourcePrefixDiscrepancy_sub]
  apply (abs_sub _ _).trans
  have hp := (abs_unitSampleSourcePrefixDiscrepancy_le_max sourcePrimeIndicator N q y hy).trans
    (sourcePrimeIndicator_prefixMax_le_classical N q hq hc)
  have hn := (abs_unitSampleSourcePrefixDiscrepancy_le_max sourcePrimeNonunitIndicator N q y hy).trans
    (sourcePrimeNonunitIndicator_prefixMax_le N q hN)
  exact add_le_add hp hn

theorem sourceUnitPrimeIndicator_prefix_average_le_classical (N Q : ℕ)
    (hN : N ≠ 0) (hQN : Q ≤ N) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 Q)
    (hc : ∀ q ∈ S, q.Coprime N) :
    (∑ q ∈ S, unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q) ≤
      (∑ q ∈ S, BombieriVinogradov.primeAPPrefixMaxError N q) +
        BombieriVinogradov.primeAPPrefixMaxError N 1 * (1 + Real.log N)^2 +
        (Real.log N / Real.log 2) * (Q + 2 * (1 + Real.log N)^2) := by
  let H : ℝ := ∑ q ∈ S, 1 / (q.totient : ℝ)
  let K : ℝ := Real.log N / Real.log 2
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (Real.log_natCast_nonneg N) hlog2.le
  have hNcard : (N.primeFactors.card : ℝ) ≤ K := primeFactors_card_le_log hN
  have hrow : ∀ q ∈ S, unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q ≤
      BombieriVinogradov.primeAPPrefixMaxError N q +
        (BombieriVinogradov.primeAPPrefixMaxError N 1 + K) / (q.totient : ℝ) +
          K * (1 + 1 / (q.totient : ℝ)) := by
    intro q hq
    have hi := Finset.mem_Icc.mp (hS hq)
    have hqcard : (q.primeFactors.card : ℝ) ≤ K := by
      apply (primeFactors_card_le_log (by omega : q ≠ 0)).trans
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hi.1) (by exact_mod_cast hi.2.trans hQN)) hlog2.le
    apply (sourceUnitPrimeIndicator_prefixMax_le N q hN hi.1 (hc q hq)).trans
    gcongr
  have hSN : S ⊆ Finset.Icc 1 N := by
    intro q hq
    have hi := Finset.mem_Icc.mp (hS hq)
    exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hQN⟩
  have hH : H ≤ (1 + Real.log N)^2 := sourceGlobalGrid_inv_totient_sum_le N S hSN
  have hcard : (S.card : ℝ) ≤ Q := by
    exact_mod_cast (show S.card ≤ Q by simpa using Finset.card_le_card hS)
  calc
    _ ≤ ∑ q ∈ S, (BombieriVinogradov.primeAPPrefixMaxError N q +
        (BombieriVinogradov.primeAPPrefixMaxError N 1 + K) / (q.totient : ℝ) +
          K * (1 + 1 / (q.totient : ℝ))) := Finset.sum_le_sum hrow
    _ = (∑ q ∈ S, BombieriVinogradov.primeAPPrefixMaxError N q) +
        BombieriVinogradov.primeAPPrefixMaxError N 1 * H + K * ((S.card : ℝ) + 2*H) := by
      dsimp [H]
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, one_mul,
        mul_add, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      change _ ≤ (∑ q ∈ S, BombieriVinogradov.primeAPPrefixMaxError N q) +
        BombieriVinogradov.primeAPPrefixMaxError N 1 * (1 + Real.log N)^2 +
          K * (Q + 2 * (1 + Real.log N)^2)
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hH
          (BombieriVinogradov.primeAPPrefixMaxError_nonneg N 1))
      · exact mul_le_mul_of_nonneg_left
          (add_le_add hcard (mul_le_mul_of_nonneg_left hH (by norm_num))) hK

theorem sourcePrimeBranch_deletion_scalar_bound (N Q : ℕ) (hN : 1 ≤ N)
    (hL : 1 ≤ Real.log (N : ℝ)) (hQ : (Q : ℝ) ≤ Real.sqrt N) :
    (Real.log N / Real.log 2) * (Q + 2 * (1 + Real.log N)^2) ≤
      (9 / Real.log 2) * Real.sqrt N * (Real.log N)^3 := by
  let L := Real.log (N : ℝ)
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hS : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
    exact_mod_cast hN
  have hpoly : (1 + L)^2 ≤ 4 * L^2 := by nlinarith [sq_nonneg (L - 1)]
  have hL3 : L ≤ L^3 := by
    calc
      L = L * 1 := by ring
      _ ≤ L * L^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) hLp.le
      _ = L^3 := by ring
  change (L / Real.log 2) * (Q + 2 * (1 + L)^2) ≤ _
  calc
    _ ≤ (L / Real.log 2) * (Real.sqrt N + 8 * L^2) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hLp.le h2.le)
      exact add_le_add hQ (by nlinarith only [hpoly])
    _ = (Real.sqrt N * L + 8 * L^3) / Real.log 2 := by ring
    _ ≤ (Real.sqrt N * L^3 + 8 * (Real.sqrt N * L^3)) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ h2.le
      apply add_le_add (mul_le_mul_of_nonneg_left hL3 (Real.sqrt_nonneg N))
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (pow_nonneg hLp.le 3) hS) (by norm_num)
    _ = _ := by dsimp [L]; ring

/-- Unconditional unit-sample maximal-prefix BV for the ordinary prime
branch with its original target-unit restriction. -/
theorem sourceUnitPrimeIndicator_prefixBV (A : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / (Real.log N)^b →
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q.Coprime N),
        unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q) ≤
          C*N/(Real.log N)^A := by
  obtain ⟨b, hb, C, hC, hbv⟩ :=
    BombieriVinogradov.standard_form ((A + 5 : ℕ) : ℝ) (by positivity)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨b, hb, 5*C + 9/Real.log 2, by positivity, ?_⟩
  filter_upwards [hbv, eventually_log_moduli_le_classical_BV_cutoff 0 b,
    hlog.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ),
    sourceBV_power_saving_log_precision (1/2) (by norm_num) 3 A]
    with N hbvN hcut hL hN hpower
  intro Q hQ
  let S := (Finset.Icc 1 Q).filter (fun q => q.Coprime N)
  have hLp : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hQN := sourceGlobalGrid_bv_range_le_target N Q b hb (by omega) hL hQ
  have hQS : (Q : ℝ) ≤ Real.sqrt N := by
    apply hQ.trans
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hLp b)).mpr
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_rpow hL hb)
  have hQcut : Q ≤ BombieriVinogradov.modulusCutoff N b := by
    apply Nat.le_floor
    simpa only [Real.sqrt_eq_rpow] using hQ
  have h1cut : 1 ≤ BombieriVinogradov.modulusCutoff N b := hcut 1 (by simp)
  have hmain : (∑ q ∈ S, BombieriVinogradov.primeAPPrefixMaxError N q) ≤
      C*N/(Real.log N)^(A+5) := by
    have hsubset : S ⊆ Finset.Icc 1 (BombieriVinogradov.modulusCutoff N b) := by
      intro q hq
      have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hQcut⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun q _ _ => BombieriVinogradov.primeAPPrefixMaxError_nonneg N q)).trans
        (by simpa only [Real.rpow_natCast] using hbvN hN)
  have hone : BombieriVinogradov.primeAPPrefixMaxError N 1 ≤ C*N/(Real.log N)^(A+5) := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 (BombieriVinogradov.modulusCutoff N b) :=
      Finset.mem_Icc.mpr ⟨le_rfl, h1cut⟩
    have hsingle : BombieriVinogradov.primeAPPrefixMaxError N 1 ≤
        ∑ q ∈ Finset.Icc 1 (BombieriVinogradov.modulusCutoff N b),
          BombieriVinogradov.primeAPPrefixMaxError N q := Finset.single_le_sum
      (fun q _ => BombieriVinogradov.primeAPPrefixMaxError_nonneg N q)
      hmem
    exact hsingle.trans (by simpa only [Real.rpow_natCast] using hbvN hN)
  have hpoly : (1 + Real.log (N : ℝ))^2 ≤ 4*(Real.log N)^2 := by
    nlinarith [sq_nonneg (Real.log (N : ℝ) - 1)]
  have hpay0 : C*N/(Real.log N)^(A+5) ≤ C*N/(Real.log N)^A := by
    simpa only [pow_zero, mul_one, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (sourceBV_log_quotient_precision N (A+5) A 0 hL (by omega)) hC.le
  have hpay2 : (C*N/(Real.log N)^(A+5)) * (4*(Real.log N)^2) ≤
      (4*C)*N/(Real.log N)^A := by
    calc
      _ = (4*C) * (N*(Real.log N)^2/(Real.log N)^(A+5)) := by ring
      _ ≤ _ := by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
          (sourceBV_log_quotient_precision N (A+5) A 2 hL (by omega))
          (show 0 ≤ 4*C by positivity)
  have hpower' : Real.sqrt (N : ℝ)*(Real.log N)^3 ≤ N/(Real.log N)^A := by
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at hpower
    simpa only [← Real.sqrt_eq_rpow] using hpower
  have hfinite := sourceUnitPrimeIndicator_prefix_average_le_classical N Q (by omega) hQN S
    (Finset.filter_subset _ _) (fun q hq => (Finset.mem_filter.mp hq).2)
  change (∑ q ∈ S, unitSampleSourcePrefixMaxError sourceUnitPrimeIndicator N q) ≤ _
  calc
    _ ≤ (∑ q ∈ S, BombieriVinogradov.primeAPPrefixMaxError N q) +
        BombieriVinogradov.primeAPPrefixMaxError N 1 * (1 + Real.log N)^2 +
        (Real.log N / Real.log 2) * (Q + 2*(1 + Real.log N)^2) := hfinite
    _ ≤ C*N/(Real.log N)^A + (4*C)*N/(Real.log N)^A +
        (9/Real.log 2) * (N/(Real.log N)^A) := by
      apply add_le_add
      · apply add_le_add (hmain.trans hpay0)
        exact (mul_le_mul hone hpoly (sq_nonneg _) (by positivity)).trans hpay2
      · have hscaled := mul_le_mul_of_nonneg_left hpower'
          (show 0 ≤ (9/Real.log 2 : ℝ) by positivity)
        exact (sourcePrimeBranch_deletion_scalar_bound N Q (by omega) hL hQS).trans
          (by simpa only [mul_assoc] using hscaled)
    _ = _ := by ring

end GoldbachChowla
