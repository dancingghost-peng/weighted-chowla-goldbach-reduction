import GoldbachChowla.Analytic.SquareTruncation
import GoldbachChowla.Analytic.SquareDivisorCountBound

/-! Finite multiplicity count for discarded square-divisor roots on the
actual triangular domain. No positivity of the triangular cutoff is
needed for this ordinary counting bound. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem divisorCountAF_mul_squareRootsAbove_card_eq_sum (m B M : ℕ)
    (hm : 0 < m) (hmM : m ≤ M) :
    divisorCountAF m * ((squareRootsAbove m B).card : ℝ) =
      ∑ b ∈ (Finset.Icc (B + 1) M).filter (fun b => b ^ 2 ∣ m), divisorCountAF m := by
  rw [squareRootsAbove_eq_range m B M hm hmM]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem triangularSquareRootsAbove_count_le_square_divisor_count (K N B : ℕ) :
    (∑ d ∈ Finset.Icc 1 ((N - 1) / K),
      ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
        ((squareRootsAbove m B).card : ℝ)) ≤
      ∑ b ∈ Finset.Icc (B + 1) N,
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => b ^ 2 ∣ m), divisorCountAF m := by
  have hswap :
      (∑ d ∈ Finset.Icc 1 ((N - 1) / K),
        ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
          ((squareRootsAbove m B).card : ℝ)) =
        ∑ m ∈ Finset.Ico 1 N,
          ∑ d ∈ (Finset.Icc 1 ((N - 1) / K)).filter
            (fun d => K * d ≤ m ∧ d ∣ m), ((squareRootsAbove m B).card : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hinner (m : ℕ) (hm : m ∈ Finset.Ico 1 N) :
      (∑ d ∈ (Finset.Icc 1 ((N - 1) / K)).filter
        (fun d => K * d ≤ m ∧ d ∣ m), ((squareRootsAbove m B).card : ℝ)) ≤
        divisorCountAF m * ((squareRootsAbove m B).card : ℝ) := by
    let T := (Finset.Icc 1 ((N - 1) / K)).filter (fun d => K * d ≤ m ∧ d ∣ m)
    have hmpos : 0 < m := (Finset.mem_Ico.mp hm).1
    have hsub : T ⊆ m.divisors := by
      intro d hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.2, hmpos.ne'⟩
    have hcard : (T.card : ℝ) ≤ divisorCountAF m := by
      change (T.card : ℝ) ≤ (m.divisors.card : ℝ)
      exact_mod_cast Finset.card_le_card hsub
    change (∑ _d ∈ T, ((squareRootsAbove m B).card : ℝ)) ≤ _
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
  rw [hswap]
  calc
    _ ≤ ∑ m ∈ Finset.Ico 1 N,
        divisorCountAF m * ((squareRootsAbove m B).card : ℝ) :=
      Finset.sum_le_sum hinner
    _ = ∑ m ∈ Finset.Ico 1 N,
        ∑ b ∈ (Finset.Icc (B + 1) N).filter (fun b => b ^ 2 ∣ m), divisorCountAF m := by
      apply Finset.sum_congr rfl
      intro m hm
      exact divisorCountAF_mul_squareRootsAbove_card_eq_sum m B N
        (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2.le
    _ = ∑ b ∈ Finset.Icc (B + 1) N,
        ∑ m ∈ (Finset.Ico 1 N).filter (fun m => b ^ 2 ∣ m), divisorCountAF m := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨hmrange, hsq⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmN⟩ := Finset.mem_Ico.mp hmrange
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN.le⟩, hsq⟩
      · intro m _ _
        exact divisorCountAF_nonneg m

theorem triangularSquareRootsAbove_count_le (K N B : ℕ) (hB : 0 < B) :
    (∑ d ∈ Finset.Icc 1 ((N - 1) / K),
      ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
        ((squareRootsAbove m B).card : ℝ)) ≤
      (N : ℝ) * (1 + Real.log N) * threeHalvesPSeries ^ 4 / Real.sqrt B :=
  (triangularSquareRootsAbove_count_le_square_divisor_count K N B).trans
    (divisorCountAF_squareDivisor_tail_count_le B N hB)

end GoldbachChowla
