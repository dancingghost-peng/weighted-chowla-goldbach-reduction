import GoldbachChowla.Analytic.MoebiusLogCancellation
import Mathlib.Algebra.Order.Floor.Semifield

/-! Real-endpoint versions of the actual Moebius reciprocal and
logarithmically weighted baselines. The change of endpoint in the logarithm
is retained explicitly. -/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace GoldbachChowla

theorem moebius_reciprocal_and_log_weighted_log_precision_real (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤
          C / (Real.log Y) ^ P ∧
        |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log (Y / n)) - 1| ≤
          C / (Real.log Y) ^ P := by
  let q : ℕ := Nat.ceil P + 1
  obtain ⟨C, hC, hbound⟩ :=
    moebius_reciprocal_and_log_weighted_log_precision (q : ℝ)
  refine ⟨(2 * C) * 2 ^ q, by positivity, ?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hbound,
    eventually_ge_atTop (4 : ℝ)] with Y hb hYfour
  let F : ℕ := ⌊Y⌋₊
  have hY0 : 0 < Y := by linarith
  have hFhalf : Y / 2 < (F : ℝ) := Nat.div_two_lt_floor (by linarith : 1 ≤ Y)
  have hFpos : 0 < (F : ℝ) := by linarith
  have hFle : (F : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hlogY : 1 ≤ Real.log Y := (logt_gt_one (by linarith)).le
  have hlogYpos : 0 < Real.log Y := lt_of_lt_of_le zero_lt_one hlogY
  have hlogFpos : 0 < Real.log (F : ℝ) := Real.log_pos (by linarith)
  have hlogFour : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hlogFourLe : 2 * Real.log (2 : ℝ) ≤ Real.log Y := by
    rw [← hlogFour]
    exact Real.log_le_log (by norm_num) hYfour
  have hlogHalf : Real.log Y - Real.log (2 : ℝ) ≤ Real.log (F : ℝ) := by
    have hh := Real.log_le_log (by linarith : 0 < Y / 2) hFhalf.le
    rwa [Real.log_div hY0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hh
  have hlogCompare : Real.log Y ≤ 2 * Real.log (F : ℝ) := by linarith
  have hratio0 : 0 ≤ Real.log (Y / (F : ℝ)) :=
    Real.log_nonneg ((one_le_div hFpos).mpr hFle)
  have hratio1 : Real.log (Y / (F : ℝ)) ≤ 1 := by
    have hratio : Y / (F : ℝ) ≤ 2 := (div_le_iff₀ hFpos).mpr (by linarith)
    exact (Real.log_le_sub_one_of_pos (div_pos hY0 hFpos)).trans (by linarith)
  have hratioAbs : |Real.log (Y / (F : ℝ))| ≤ 1 := by
    rwa [abs_of_nonneg hratio0]
  have hPq : P ≤ (q : ℝ) :=
    (Nat.le_ceil P).trans (by dsimp [q]; exact_mod_cast Nat.le_succ (Nat.ceil P))
  have hpowP : (Real.log Y) ^ P ≤ (Real.log Y) ^ q := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hlogY hPq
  have hpow : (Real.log Y) ^ P ≤ 2 ^ q * (Real.log (F : ℝ)) ^ q := by
    calc
      _ ≤ (Real.log Y) ^ q := hpowP
      _ ≤ (2 * Real.log (F : ℝ)) ^ q := by gcongr
      _ = _ := mul_pow _ _ _
  have htransfer : (2 * C) / (Real.log (F : ℝ)) ^ q ≤
      ((2 * C) * 2 ^ q) / (Real.log Y) ^ P := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogYpos P)).mpr
    calc
      _ ≤ ((2 * C) / (Real.log (F : ℝ)) ^ q) *
          (2 ^ q * (Real.log (F : ℝ)) ^ q) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by field_simp
  have hmass : |∑ n ∈ Finset.Icc 1 F, (ArithmeticFunction.moebius n : ℝ) / n| ≤
      C / (Real.log (F : ℝ)) ^ q := by
    simpa only [Real.rpow_natCast] using hb.1
  have hweighted : |(∑ n ∈ Finset.Icc 1 F,
      ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log ((F : ℝ) / n)) - 1| ≤
      C / (Real.log (F : ℝ)) ^ q := by
    simpa only [Real.rpow_natCast] using hb.2
  have heq : (∑ n ∈ Finset.Icc 1 F,
      ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log (Y / n)) =
      (∑ n ∈ Finset.Icc 1 F,
        ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log ((F : ℝ) / n)) +
        Real.log (Y / (F : ℝ)) *
          (∑ n ∈ Finset.Icc 1 F, (ArithmeticFunction.moebius n : ℝ) / n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div hY0.ne' hnpos.ne', Real.log_div hFpos.ne' hnpos.ne',
      Real.log_div hY0.ne' hFpos.ne']
    ring
  have hweightY : |(∑ n ∈ Finset.Icc 1 F,
      ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log (Y / n)) - 1| ≤
      (2 * C) / (Real.log (F : ℝ)) ^ q := by
    rw [heq]
    calc
      _ = |((∑ n ∈ Finset.Icc 1 F,
          ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log ((F : ℝ) / n)) - 1) +
          Real.log (Y / (F : ℝ)) *
            (∑ n ∈ Finset.Icc 1 F, (ArithmeticFunction.moebius n : ℝ) / n)| := by
        congr 1
        ring
      _ ≤ |(∑ n ∈ Finset.Icc 1 F,
          ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log ((F : ℝ) / n)) - 1| +
          |Real.log (Y / (F : ℝ)) *
            (∑ n ∈ Finset.Icc 1 F, (ArithmeticFunction.moebius n : ℝ) / n)| := abs_add_le _ _
      _ ≤ C / (Real.log (F : ℝ)) ^ q + C / (Real.log (F : ℝ)) ^ q := by
        apply add_le_add hweighted
        rw [abs_mul]
        calc
          _ ≤ 1 * |∑ n ∈ Finset.Icc 1 F, (ArithmeticFunction.moebius n : ℝ) / n| :=
            mul_le_mul_of_nonneg_right hratioAbs (abs_nonneg _)
          _ ≤ _ := by simpa only [one_mul] using hmass
      _ = _ := by ring
  have hdouble : C / (Real.log (F : ℝ)) ^ q ≤
      (2 * C) / (Real.log (F : ℝ)) ^ q := by
    have hp : 0 ≤ C / (Real.log (F : ℝ)) ^ q := by positivity
    calc
      C / (Real.log (F : ℝ)) ^ q ≤ 2 * (C / (Real.log (F : ℝ)) ^ q) := by linarith
      _ = (2 * C) / (Real.log (F : ℝ)) ^ q := by ring
  constructor
  · exact hmass.trans (hdouble.trans htransfer)
  · exact hweightY.trans htransfer

end GoldbachChowla
