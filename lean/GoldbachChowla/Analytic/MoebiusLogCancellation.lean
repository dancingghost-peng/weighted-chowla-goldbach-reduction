import GoldbachChowla.Analytic.MertensLogPowerBounds
import GoldbachChowla.Analytic.RealDirichletAbel
import GoldbachChowla.Analytic.RealDirichletTailLimit
import GoldbachChowla.Analytic.MoebiusDirichletSummable
import GoldbachChowla.Analytic.MoebiusLogPartial

/-! The actual reciprocal and logarithmically weighted Moebius baselines.
Uniform right-half-plane Abel tails identify the constants at one, without
asserting unordered summability of the conditional series at one. -/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology BigOperators

namespace GoldbachChowla

theorem moebiusDirichlet_uniform_truncation (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ σ ∈ Ioc (1 : ℝ) 2,
        |(∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ σ) -
            moebiusDirichletPartial σ N| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) ∧
          |(∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * Real.log n / (n : ℝ) ^ σ) -
            moebiusLogDirichletPartial σ N| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by
  obtain ⟨C, hC, hbound₀⟩ := moebiusMertens_real_logPower ((p + 4 : ℕ) : ℝ)
  have hbound : ∀ᶠ t : ℝ in atTop,
      |∑ n ∈ Finset.Icc 0 ⌊t⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤
        C * t / (Real.log t) ^ (p + 4) := by
    simpa only [Real.rpow_natCast] using hbound₀
  obtain ⟨R, hR⟩ := eventually_atTop.mp hbound
  refine ⟨8 * C, by positivity, ?_⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually_ge_atTop R, hcast.eventually_ge_atTop 3]
    with N hNR hNthree
  intro σ hσ
  have hN : 1 < (N : ℝ) := by linarith
  have hlogN : 1 ≤ Real.log (N : ℝ) := (logt_gt_one hNthree).le
  have hM : ∀ t : ℝ, (N : ℝ) ≤ t →
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℝ)| ≤
        C * t / (Real.log t) ^ (p + 4) := fun t ht => hR t (hNR.trans ht)
  have hfinite (M : ℕ) (hNM : N ≤ M) :=
    realDirichletAbel_tail_bound (fun n => (ArithmeticFunction.moebius n : ℝ))
      p C σ N M hNM hN hlogN hC ⟨hσ.1.le, hσ.2⟩ hM
  constructor
  · exact abs_tsum_sub_sum_Icc_le_of_Ioc_bound _
      (moebius_real_dirichlet_summable hσ.1) N _ (fun M hNM => (hfinite M hNM).1)
  · exact abs_tsum_sub_sum_Icc_le_of_Ioc_bound _
      (moebius_log_real_dirichlet_summable hσ.1) N _ (fun M hNM => (hfinite M hNM).2)

theorem moebiusReciprocal_and_logMoment_precision (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |moebiusReciprocalPartial N| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) ∧
        |moebiusLogMomentPartial N + 1| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by
  obtain ⟨C, hC, hbound⟩ := moebiusDirichlet_uniform_truncation p
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with N hN
  exact ⟨moebiusReciprocalPartial_bound_of_uniform_tail N _ (fun σ hσ => (hN σ hσ).1),
    moebiusLogMomentPartial_bound_of_uniform_tail N _ (fun σ hσ => (hN σ hσ).2)⟩

/-- Both actual baselines have every fixed positive integral logarithmic
precision. The constants zero and one are identified by inverse zeta. -/
theorem moebius_baseline_log_precision (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |moebiusReciprocalPartial N| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) ∧
        |moebiusLogWeightedPartial N - 1| ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by
  obtain ⟨C, hC, hbound⟩ := moebiusReciprocal_and_logMoment_precision (p + 1)
  refine ⟨2 * C, by positivity, ?_⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hcast.eventually_ge_atTop 3] with N hb hNthree
  have hN : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hL : 1 ≤ Real.log (N : ℝ) := (logt_gt_one hNthree).le
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have he : (p + 1) + 1 = p + 2 := by omega
  have hrec : |moebiusReciprocalPartial N| ≤ C / (Real.log (N : ℝ)) ^ (p + 2) := by
    simpa only [he] using hb.1
  have hmom : |moebiusLogMomentPartial N + 1| ≤ C / (Real.log (N : ℝ)) ^ (p + 2) := by
    simpa only [he] using hb.2
  have hp : (Real.log (N : ℝ)) ^ (p + 1) ≤ (Real.log (N : ℝ)) ^ (p + 2) := by
    have hh := le_mul_of_one_le_right (pow_nonneg hLpos.le (p + 1)) hL
    simpa only [he, pow_succ] using hh
  have hweak : C / (Real.log (N : ℝ)) ^ (p + 2) ≤
      C / (Real.log (N : ℝ)) ^ (p + 1) :=
    div_le_div_of_nonneg_left hC.le (pow_pos hLpos _) hp
  have hfactor : Real.log (N : ℝ) * (C / (Real.log (N : ℝ)) ^ (p + 2)) =
      C / (Real.log (N : ℝ)) ^ (p + 1) := by
    rw [show p + 2 = (p + 1) + 1 by omega, pow_succ]
    field_simp
  have hweighted : |moebiusLogWeightedPartial N - 1| ≤
      2 * C / (Real.log (N : ℝ)) ^ (p + 1) := by
    have heq : moebiusLogWeightedPartial N - 1 =
        Real.log N * moebiusReciprocalPartial N - (moebiusLogMomentPartial N + 1) := by
      rw [moebiusLogWeightedPartial_eq N hN]
      ring
    calc
      _ ≤ |Real.log N * moebiusReciprocalPartial N| + |moebiusLogMomentPartial N + 1| := by
        rw [heq]
        exact abs_sub _ _
      _ = Real.log N * |moebiusReciprocalPartial N| + |moebiusLogMomentPartial N + 1| := by
        rw [abs_mul, abs_of_nonneg hLpos.le]
      _ ≤ Real.log N * (C / (Real.log N) ^ (p + 2)) + C / (Real.log N) ^ (p + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hrec hLpos.le) hmom
      _ ≤ C / (Real.log N) ^ (p + 1) + C / (Real.log N) ^ (p + 1) :=
        add_le_add hfactor.le hweak
      _ = _ := by ring
  exact ⟨(hrec.trans hweak).trans (by
    have hh : 0 ≤ C / (Real.log (N : ℝ)) ^ (p + 1) := by positivity
    calc
      C / (Real.log (N : ℝ)) ^ (p + 1) ≤ 2 * (C / (Real.log (N : ℝ)) ^ (p + 1)) := by linarith
      _ = _ := by ring), hweighted⟩

private theorem moebius_sum_remove_zero (f : ℕ → ℝ) (hf : f 0 = 0) (N : ℕ) :
    (∑ n ∈ Finset.Icc 0 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n := by
  have hset : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp), hf, zero_add]

/-- The two classical baselines, stated as literal sums of the actual
Moebius function, with an arbitrary fixed real logarithmic precision. -/
theorem moebius_reciprocal_and_log_weighted_log_precision (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / n| ≤
          C / (Real.log (N : ℝ)) ^ P ∧
        |(∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log ((N : ℝ) / n)) - 1| ≤
          C / (Real.log (N : ℝ)) ^ P := by
  obtain ⟨C, hC, hbound⟩ := moebius_baseline_log_precision (Nat.ceil P)
  refine ⟨C, hC, ?_⟩
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hcast.eventually_ge_atTop 3] with N hb hNthree
  have hL : 1 ≤ Real.log (N : ℝ) := (logt_gt_one hNthree).le
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hP : P ≤ ((Nat.ceil P + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil P).trans (by exact_mod_cast Nat.le_succ (Nat.ceil P))
  have hp : (Real.log (N : ℝ)) ^ P ≤ (Real.log (N : ℝ)) ^ (Nat.ceil P + 1) := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hL hP
  have hweak : C / (Real.log (N : ℝ)) ^ (Nat.ceil P + 1) ≤
      C / (Real.log (N : ℝ)) ^ P :=
    div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hLpos P) hp
  have hrec : moebiusReciprocalPartial N =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / n := by
    unfold moebiusReciprocalPartial moebiusDirichletPartial
    simp only [Real.rpow_one]
    exact moebius_sum_remove_zero _ (by simp) N
  have hweight : moebiusLogWeightedPartial N =
      ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log ((N : ℝ) / n) := by
    unfold moebiusLogWeightedPartial
    exact moebius_sum_remove_zero _ (by simp) N
  rw [← hrec, ← hweight]
  exact ⟨hb.1.trans hweak, hb.2.trans hweak⟩

end GoldbachChowla
