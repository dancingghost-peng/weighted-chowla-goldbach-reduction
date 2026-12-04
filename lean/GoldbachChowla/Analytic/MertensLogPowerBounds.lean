import GoldbachChowla.Analytic.Mertens

/-! Arbitrary logarithmic precision for the actual Moebius partial sums.
This is a consequence of the proved tenth-root exponential Mertens bound. -/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace GoldbachChowla

theorem moebius_log_rpow_exp_tenth_decay (c P : ℝ) (hc : 0 < c) :
    Tendsto (fun X : ℝ => (Real.log X) ^ P *
      Real.exp (-c * moebiusContourScale X)) atTop (𝓝 0) := by
  have hb := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (10 * P) c hc).comp moebiusContourScale_tendsto
  change Tendsto (fun X : ℝ => (moebiusContourScale X) ^ (10 * P) *
    Real.exp (-c * moebiusContourScale X)) atTop (𝓝 0) at hb
  apply hb.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hpow : (moebiusContourScale X) ^ (10 * P) = (Real.log X) ^ P := by
    unfold moebiusContourScale
    calc
      ((Real.log X) ^ ((1 : ℝ) / 10)) ^ (10 * P) =
          (Real.log X) ^ (((1 : ℝ) / 10) * (10 * P)) :=
        (Real.rpow_mul (Real.log_nonneg hX) _ _).symm
      _ = _ := by congr 1; ring
  rw [hpow]

/-- A genuine estimate for the actual finite Moebius sum, for every fixed
real logarithmic exponent. There are no arithmetic estimate premises. -/
theorem moebiusMertens_logPower (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ)‖ ≤
        C * X / (Real.log X) ^ P := by
  obtain ⟨d, hd, C, hC, hbound⟩ := moebiusMertens_finite
  have hsmall := (moebius_log_rpow_exp_tenth_decay d P hd).eventually_le_const
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hsmall, eventually_gt_atTop (1 : ℝ)] with X hb hs hX
  have hXpos : 0 < X := lt_trans zero_lt_one hX
  have hp : 0 < (Real.log X) ^ P := Real.rpow_pos_of_pos (Real.log_pos hX) _
  have he : Real.exp (-d * moebiusContourScale X) ≤ 1 / (Real.log X) ^ P := by
    apply (le_div_iff₀ hp).mpr
    simpa only [mul_comm] using hs
  change ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ)‖ ≤
    C * X * Real.exp (-d * moebiusContourScale X) at hb
  exact hb.trans (by
    calc
      C * X * Real.exp (-d * moebiusContourScale X) ≤ C * X * (1 / (Real.log X) ^ P) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring)

theorem moebiusMertens_logPower_nat (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ)‖ ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ P := by
  obtain ⟨C, hC, hbound⟩ := moebiusMertens_logPower P
  refine ⟨C, hC, ?_⟩
  have hn := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hbound
  simpa only [Nat.floor_natCast] using hn

theorem moebiusMertens_real_logPower (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      |∑ n ∈ Finset.Icc 0 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤
        C * X / (Real.log X) ^ P := by
  have hcast (N : ℕ) :
      Complex.ofReal (∑ n ∈ Finset.Icc 0 N, (ArithmeticFunction.moebius n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) := by
    calc
      _ = ∑ n ∈ Finset.Icc 0 N, (ArithmeticFunction.moebius n : ℂ) := by norm_cast
      _ = _ := by
        have hset : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hset, Finset.sum_insert (by simp)]
        simp
  obtain ⟨C, hC, hbound⟩ := moebiusMertens_logPower P
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with X hb
  have hnorm : ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℂ)‖ =
      |∑ n ∈ Finset.Icc 0 ⌊X⌋₊, (ArithmeticFunction.moebius n : ℝ)| := by
    calc
      _ = ‖Complex.ofReal (∑ n ∈ Finset.Icc 0 ⌊X⌋₊,
          (ArithmeticFunction.moebius n : ℝ))‖ := congrArg norm (hcast ⌊X⌋₊).symm
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hb
  exact hb

end GoldbachChowla
