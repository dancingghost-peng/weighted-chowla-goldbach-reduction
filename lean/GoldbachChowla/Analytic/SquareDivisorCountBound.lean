import GoldbachChowla.Analytic.DivisorSubmultiplicative
import GoldbachChowla.Analytic.DivisorSquareTail

/-! Finite ordinary counts for discarded square-divisor terms.
The divisor multiplicity is retained before summing over the discarded
square root, including all natural upper endpoints. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem divisorCountAF_square_multiples_sum_le (b M : ℕ) (hb : 0 < b) :
    (∑ m ∈ (Finset.Icc 1 M).filter (fun m => b ^ 2 ∣ m), divisorCountAF m) ≤
      (divisorCountAF b) ^ 2 * ((M : ℝ) / (b : ℝ) ^ 2) * (1 + Real.log M) := by
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have hquot : ((M / b ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (b : ℝ) ^ 2 := by
    calc
      _ ≤ (M : ℝ) / ((b ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = _ := by rw [Nat.cast_pow]
  have hharm : realHarmonic (M / b ^ 2) ≤ 1 + Real.log M := by
    apply (realHarmonic_mono (Nat.div_le_self M (b ^ 2))).trans
    rw [realHarmonic_eq]
    exact harmonic_le_one_add_log M
  have hproduct : ((M / b ^ 2 : ℕ) : ℝ) * realHarmonic (M / b ^ 2) ≤
      ((M : ℝ) / (b : ℝ) ^ 2) * (1 + Real.log M) :=
    mul_le_mul hquot hharm (realHarmonic_nonneg _)
      (div_nonneg (Nat.cast_nonneg M) (sq_nonneg (b : ℝ)))
  calc
    _ = ∑ u ∈ Finset.Icc 1 (M / b ^ 2), divisorCountAF (b ^ 2 * u) :=
      paper_multiples_weighted_sum hb2 M divisorCountAF
    _ ≤ ∑ u ∈ Finset.Icc 1 (M / b ^ 2),
        (divisorCountAF b) ^ 2 * divisorCountAF u :=
      Finset.sum_le_sum (fun u _ => divisorCountAF_square_mul_le b u)
    _ = (divisorCountAF b) ^ 2 *
        ∑ u ∈ Finset.Icc 1 (M / b ^ 2), divisorCountAF u :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (divisorCountAF b) ^ 2 *
        (((M / b ^ 2 : ℕ) : ℝ) * realHarmonic (M / b ^ 2)) :=
      mul_le_mul_of_nonneg_left (divisorCountAF_sum_le _) (sq_nonneg _)
    _ ≤ (divisorCountAF b) ^ 2 *
        (((M : ℝ) / (b : ℝ) ^ 2) * (1 + Real.log M)) :=
      mul_le_mul_of_nonneg_left hproduct (sq_nonneg _)
    _ = _ := by ring

theorem divisorCountAF_squareDivisor_tail_count_le (B M : ℕ) (hB : 0 < B) :
    (∑ b ∈ Finset.Icc (B + 1) M,
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => b ^ 2 ∣ m), divisorCountAF m) ≤
      (M : ℝ) * (1 + Real.log M) * threeHalvesPSeries ^ 4 / Real.sqrt B := by
  have hscale : 0 ≤ (M : ℝ) * (1 + Real.log M) :=
    mul_nonneg (Nat.cast_nonneg M)
      (add_nonneg zero_le_one (Real.log_natCast_nonneg M))
  calc
    _ ≤ ∑ b ∈ Finset.Icc (B + 1) M,
        (divisorCountAF b) ^ 2 * ((M : ℝ) / (b : ℝ) ^ 2) * (1 + Real.log M) := by
      apply Finset.sum_le_sum
      intro b hb
      have hbpos : 0 < b := by
        have hb1 := (Finset.mem_Icc.mp hb).1
        omega
      exact divisorCountAF_square_multiples_sum_le b M hbpos
    _ = ((M : ℝ) * (1 + Real.log M)) *
        ∑ b ∈ Finset.Icc (B + 1) M, (divisorCountAF b) ^ 2 / (b : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ((M : ℝ) * (1 + Real.log M)) *
        (threeHalvesPSeries ^ 4 / Real.sqrt B) :=
      mul_le_mul_of_nonneg_left (divisorCountAF_square_finite_tail_le B M hB) hscale
    _ = _ := by ring

end GoldbachChowla
