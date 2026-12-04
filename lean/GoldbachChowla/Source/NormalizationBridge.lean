import GoldbachChowla.Source.SmallFactorCancellation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

/-- The shell guard implements exactly the zero extension outside the
finite source interval; no nonzero term is lost at either endpoint. -/
theorem actualSource_eq_zero_outside_range (s : Shell) (N n : ℕ)
    (hn : n ∉ Finset.Ico 1 N) : actualSource s N n = 0 := by
  by_contra hF
  have hJ := (actualSource_support s N n hF).1
  have hn1 := actualSource_nonzero_gt_one s N n hF
  have hN : 0 < N := by
    by_contra hN
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst N
    have hupper : (n : ℝ) ≤ 0 := by simpa using hJ.2
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith
  exact hn (Finset.mem_Ico.mpr ⟨by omega, shellMem_lt_target s hN hJ⟩)

theorem small_threshold_iff_rpow (p n : ℕ) (hp : 0 < p) (hn : 1 < n) :
    p^16 < n ↔ (p : ℝ) < (n : ℝ)^(1/16 : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [small_threshold_iff_log p n hp hn,
    ← Real.log_lt_log_iff hpR (Real.rpow_pos_of_pos hnR (1/16)),
    Real.log_rpow hnR, div_lt_iff₀ hlog]

theorem rough_threshold_iff_rpow (p n : ℕ) (hp : 0 < p) (hn : 1 < n) :
    n ≤ p^16 ↔ (n : ℝ)^(1/16 : ℝ) ≤ p := by
  simpa only [not_lt] using not_congr (small_threshold_iff_rpow p n hp hn)

theorem divisor_cutoff_iff_rpow (d n : ℕ) (hd : 0 < d) (hn : 1 < n) :
    d^24 ≤ n^11 ↔ (d : ℝ) ≤ (n : ℝ)^(11/24 : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [divisor_cutoff_iff_log d n hd hn,
    ← Real.log_le_log_iff hdR (Real.rpow_pos_of_pos hnR (11/24)),
    Real.log_rpow hnR, div_le_iff₀ hlog]

/-- These conclusions concern `h 1_E`, before the unit projection and
the factor `log n` in the actual source. -/
theorem sourceRegion_integerWeight_nonzero_rough (s : Shell) (N n : ℕ)
    (hE : sourceRegion s N n) (hw : integerWeight n ≠ 0) :
    AllPrimeFactorsRough n := by
  rcases hE with hprime | hcomposite
  · exact allPrimeFactorsRough_prime n hprime.2
  · exact integerWeight_nonzero_rough_of_coagulation n
      (integerWeight_ne_zero_gt_one n hw) hcomposite.1.2.2 hw

theorem sourceRegion_integerWeight_nonzero_squarefree (s : Shell) (N n : ℕ)
    (hE : sourceRegion s N n) (hw : integerWeight n ≠ 0) : Squarefree n := by
  have hrough := sourceRegion_integerWeight_nonzero_rough s N n hE hw
  rcases hE with hprime | hcomposite
  · exact hprime.2.prime.squarefree
  · exact squarefree_of_rough_of_no_large_square n hrough hcomposite.2

theorem sourceRegion_integerWeight_nonzero_factor_count (s : Shell) (N n : ℕ)
    (hE : sourceRegion s N n) (hw : integerWeight n ≠ 0) :
    n.primeFactorsList.length ≤ 16 :=
  primeFactorsList_length_le_sixteen_of_rough n (integerWeight_ne_zero_gt_one n hw)
    (sourceRegion_integerWeight_nonzero_rough s N n hE hw)

theorem sourceRegion_integerWeight_nonzero_divisor_card (s : Shell) (N n : ℕ)
    (hE : sourceRegion s N n) (hw : integerWeight n ≠ 0) : n.divisors.card ≤ 2^16 := by
  rw [divisors_card_eq_two_pow_of_squarefree n
    (sourceRegion_integerWeight_nonzero_squarefree s N n hE hw)]
  exact Nat.pow_le_pow_right Nat.zero_lt_two
    (sourceRegion_integerWeight_nonzero_factor_count s N n hE hw)

theorem integerWeight_abs_le_uniform_on_sourceRegion (s : Shell) (N n : ℕ)
    (hE : sourceRegion s N n) : |integerWeight n| ≤ (16/5 : ℝ) * 2^16 := by
  by_cases hw : integerWeight n = 0
  · rw [hw, abs_zero]
    norm_num
  · have hc : (n.divisors.card : ℝ) ≤ (2 : ℝ)^16 := by
      exact_mod_cast sourceRegion_integerWeight_nonzero_divisor_card s N n hE hw
    calc
      _ ≤ (n.divisors.card : ℝ) * (16/5 : ℝ) := integerWeight_abs_le n
      _ ≤ (2 : ℝ)^16 * (16/5 : ℝ) := mul_le_mul_of_nonneg_right hc (by norm_num)
      _ = _ := by ring

theorem integerWeight_region_indicator_abs_le (s : Shell) (N n : ℕ) :
    |integerWeight n| * (if sourceRegion s N n then 1 else 0) ≤ (16/5 : ℝ) * 2^16 := by
  by_cases hE : sourceRegion s N n
  · simpa only [if_pos hE, mul_one] using integerWeight_abs_le_uniform_on_sourceRegion s N n hE
  · simp [hE]

end GoldbachChowla
