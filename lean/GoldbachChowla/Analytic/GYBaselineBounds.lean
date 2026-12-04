import GoldbachChowla.Analytic.GYPartialConvolution
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Elementary bounds for the actual Moebius baselines at all endpoints
Y>=1, complementing the proved asymptotic cancellation estimates. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators

namespace GoldbachChowla

theorem gyMuBaseline_reciprocal_bound {Y : ℝ} (hY : 1 ≤ Y) :
    |gyMuMassBaselineReal Y| ≤ 1+Real.log Y := by
  have hYpos : 0 < Y := by linarith
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, 1/(n : ℝ)) ≤ 1+Real.log Y := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
      harmonic_floor_le_one_add_log Y hY
  unfold gyMuMassBaselineReal
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, |(ArithmeticFunction.moebius n : ℝ)/(n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, 1/(n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      rw [abs_div,hnabs]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    _ ≤ _ := hsum

theorem gyMuBaseline_log_bound {Y : ℝ} (hY : 1 ≤ Y) :
    |gyMuLogBaselineReal Y-1| ≤ 2*(1+Real.log Y)^2 := by
  have hYpos : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, 1/(n : ℝ)) ≤ 1+Real.log Y := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
      harmonic_floor_le_one_add_log Y hY
  have hv : |gyMuLogBaselineReal Y| ≤ Real.log Y*(1+Real.log Y) := by
    unfold gyMuLogBaselineReal
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          |((ArithmeticFunction.moebius n : ℝ)/(n : ℝ))*Real.log (Y/(n : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (1/(n : ℝ))*Real.log Y := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn'.1
        have hnpos : (0 : ℝ) < n := by linarith
        have hnY : (n : ℝ) ≤ Y := (Nat.cast_le.mpr hn'.2).trans (Nat.floor_le hYpos.le)
        have hl0 : 0 ≤ Real.log (Y/(n : ℝ)) := Real.log_nonneg ((one_le_div hnpos).mpr hnY)
        have hl1 : Real.log (Y/(n : ℝ)) ≤ Real.log Y := by
          rw [Real.log_div hYpos.ne' hnpos.ne']
          exact sub_le_self _ (Real.log_nonneg hn1)
        have hc : |(ArithmeticFunction.moebius n : ℝ)/(n : ℝ)| ≤ 1/(n : ℝ) := by
          have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_pos hnpos
          rw [abs_div,hnabs]
          apply div_le_div_of_nonneg_right _ hnpos.le
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
        rw [abs_mul,abs_of_nonneg hl0]
        exact mul_le_mul hc hl1 hl0 (by positivity)
      _ = Real.log Y*(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, 1/(n : ℝ)) := by rw [← Finset.sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hlog
  have ht : |gyMuLogBaselineReal Y-1| ≤ |gyMuLogBaselineReal Y|+1 := by
    simpa using abs_sub (gyMuLogBaselineReal Y) 1
  nlinarith

theorem gyMuBaselines_trivial_bound {Y M : ℝ} (hY : 1 ≤ Y) (hYM : Y ≤ M) :
    |gyMuMassBaselineReal Y| ≤ 2*(1+Real.log M)^2 ∧
    |gyMuLogBaselineReal Y-1| ≤ 2*(1+Real.log M)^2 := by
  have hYpos : 0 < Y := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (hY.trans hYM)
  have hlog : Real.log Y ≤ Real.log M := Real.log_le_log hYpos hYM
  have hmass := gyMuBaseline_reciprocal_bound hY
  have hweighted := gyMuBaseline_log_bound hY
  have hsq : (1+Real.log Y)^2 ≤ (1+Real.log M)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  constructor
  · nlinarith [sq_nonneg (Real.log M)]
  · exact hweighted.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))

end GoldbachChowla
