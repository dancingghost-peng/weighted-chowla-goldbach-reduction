import GoldbachChowla.Analytic.DivisorSecondMoment
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! A uniform finite square tail of the actual divisor count. A fixed
convergent p-series pays the fourth divisor convolution; no sharp
logarithmic tail asymptotic or Euler-product identification is required. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem rpow_divisor_convolution_prefix (f g : ℕ → ℝ) (p : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, f d * g (n / d)) / (n : ℝ) ^ p) =
      ∑ d ∈ Finset.Icc 1 N, (f d / (d : ℝ) ^ p) *
        ∑ k ∈ Finset.Icc 1 (N / d), g k / (k : ℝ) ^ p := by
  have heq :
      (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, f d * g (n / d)) / (n : ℝ) ^ p) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
          (f d / (d : ℝ) ^ p) * (g (n / d) / ((n / d : ℕ) : ℝ) ^ p) := by
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    rw [div_mul_div_comm,
      ← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d)),
      ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [heq]
  exact divisor_convolution_prefix (fun n => f n / (n : ℝ) ^ p)
    (fun n => g n / (n : ℝ) ^ p) N

theorem rpow_divisor_convolution_sum_le (f g : ℕ → ℝ) (p : ℝ) (N : ℕ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    (∑ n ∈ Finset.Icc 1 N, (∑ d ∈ n.divisors, f d * g (n / d)) / (n : ℝ) ^ p) ≤
      (∑ d ∈ Finset.Icc 1 N, f d / (d : ℝ) ^ p) *
        (∑ k ∈ Finset.Icc 1 N, g k / (k : ℝ) ^ p) := by
  rw [rpow_divisor_convolution_prefix, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg (hf d) (Real.rpow_nonneg (Nat.cast_nonneg d) p))
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.div_le_self N d))
  intro k _ _
  exact div_nonneg (hg k) (Real.rpow_nonneg (Nat.cast_nonneg k) p)

theorem divisorCountAF_rpow_sum_le (p : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorCountAF n / (n : ℝ) ^ p) ≤
      (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ p) ^ 2 := by
  have h := rpow_divisor_convolution_sum_le (fun _ => 1) (fun _ => 1) p N
    (fun _ => zero_le_one) (fun _ => zero_le_one)
  simpa only [one_mul, ← divisorCountAF_eq_sum, pow_two] using h

theorem divisorQuadAF_rpow_sum_le (p : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorQuadAF n / (n : ℝ) ^ p) ≤
      (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ p) ^ 4 := by
  simp_rw [divisorQuadAF_apply]
  have h := rpow_divisor_convolution_sum_le divisorCountAF divisorCountAF p N
    divisorCountAF_nonneg divisorCountAF_nonneg
  apply h.trans
  have hb := divisorCountAF_rpow_sum_le p N
  have hpos : 0 ≤ ∑ n ∈ Finset.Icc 1 N, divisorCountAF n / (n : ℝ) ^ p :=
    Finset.sum_nonneg (fun n _ =>
      div_nonneg (divisorCountAF_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) p))
  have hh := mul_le_mul hb hb hpos (sq_nonneg _)
  nlinarith only [hh]

def threeHalvesPSeries : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2)

theorem threeHalvesPSeries_pos : 0 < threeHalvesPSeries := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h : (∑ n ∈ ({1} : Finset ℕ), 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      ∑' n : ℕ, 1 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
    Summable.sum_le_tsum _ (fun n _ => by positivity) hsum
  have hge : 1 ≤ threeHalvesPSeries := by simpa [threeHalvesPSeries] using h
  exact lt_of_lt_of_le zero_lt_one hge

theorem divisorQuadAF_threeHalves_sum_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorQuadAF n / (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      threeHalvesPSeries ^ 4 := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hp : (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      threeHalvesPSeries :=
    Summable.sum_le_tsum _ (fun n _ => by positivity) hsum
  exact (divisorQuadAF_rpow_sum_le ((3 : ℝ) / 2) N).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun n _ => by positivity)) hp 4)

theorem divisorCountAF_square_finite_tail_le (B M : ℕ) (hB : 0 < B) :
    (∑ n ∈ Finset.Icc (B + 1) M, (divisorCountAF n) ^ 2 / (n : ℝ) ^ 2) ≤
      threeHalvesPSeries ^ 4 / Real.sqrt B := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc (B + 1) M) :
      (divisorCountAF n) ^ 2 / (n : ℝ) ^ 2 ≤
        (1 / (B : ℝ) ^ ((1 : ℝ) / 2)) *
          (divisorQuadAF n / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hBn : B ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (hB.trans_le hBn)
    have hroot : (B : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg B) (by exact_mod_cast hBn) (by norm_num)
    have hinv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hBpos ((1 : ℝ) / 2)) hroot
    have hfactor : (n : ℝ) ^ 2 =
        (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hnpos]
      norm_num [Real.rpow_two]
    calc
      _ = ((divisorCountAF n) ^ 2 / (n : ℝ) ^ ((3 : ℝ) / 2)) *
          (1 / (n : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [hfactor]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ (divisorQuadAF n / (n : ℝ) ^ ((3 : ℝ) / 2)) *
          (1 / (B : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul
          (div_le_div_of_nonneg_right (divisorCountAF_square_le_quad n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) ((3 : ℝ) / 2)))
          hinv (by positivity)
          (div_nonneg (divisorQuadAF_nonneg n)
            (Real.rpow_nonneg (Nat.cast_nonneg n) ((3 : ℝ) / 2)))
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∑ n ∈ Finset.Icc (B + 1) M,
        (1 / (B : ℝ) ^ ((1 : ℝ) / 2)) *
          (divisorQuadAF n / (n : ℝ) ^ ((3 : ℝ) / 2)) := Finset.sum_le_sum hpoint
    _ = (1 / (B : ℝ) ^ ((1 : ℝ) / 2)) *
        ∑ n ∈ Finset.Icc (B + 1) M, divisorQuadAF n / (n : ℝ) ^ ((3 : ℝ) / 2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (B : ℝ) ^ ((1 : ℝ) / 2)) *
        ∑ n ∈ Finset.Icc 1 M, divisorQuadAF n / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc (by omega) le_rfl)
      intro n _ _
      exact div_nonneg (divisorQuadAF_nonneg n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) ((3 : ℝ) / 2))
    _ ≤ (1 / (B : ℝ) ^ ((1 : ℝ) / 2)) * threeHalvesPSeries ^ 4 :=
      mul_le_mul_of_nonneg_left (divisorQuadAF_threeHalves_sum_le M) (by positivity)
    _ = _ := by rw [Real.sqrt_eq_rpow]; ring

theorem divisorCount_square_finite_tail_le (B M : ℕ) (hB : 0 < B) :
    (∑ n ∈ Finset.Icc (B + 1) M, ((n.divisors.card : ℝ)) ^ 2 / (n : ℝ) ^ 2) ≤
      threeHalvesPSeries ^ 4 / Real.sqrt B := by
  exact divisorCountAF_square_finite_tail_le B M hB

end GoldbachChowla
