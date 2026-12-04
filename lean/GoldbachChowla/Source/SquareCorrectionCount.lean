import GoldbachChowla.Source.IntegerWeight
import GoldbachChowla.Analytic.TotientSquareTail

/-! Finite cardinality bounds for the actual large-square correction.
The union bound uses every possible square base, not a prime-counting
estimate. All bounds are uniform in the upper target. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def squareMultipleSet (N K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∃ b ∈ Finset.Icc K N, b^2 ∣ n)

def squareCorrectionSet (s : Shell) (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun n => shellMem s N n ∧ largeSquareCorrection n)

theorem squareMultipleSet_eq_union (N K : ℕ) :
    squareMultipleSet N K = (Finset.Icc K N).biUnion
      (fun b => (Finset.Icc 1 N).filter (fun n => b^2 ∣ n)) := by
  ext n
  simp only [squareMultipleSet, Finset.mem_filter, Finset.mem_biUnion]
  aesop

theorem square_multiples_card (N b : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => b^2 ∣ n)).card = N/(b^2) := by
  have hset : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hset, Nat.Ioc_filter_dvd_card_eq_div]

theorem squareMultipleSet_card_le (N K : ℕ) (hK : 0 < K) :
    ((squareMultipleSet N K).card : ℝ) ≤ 2*(N : ℝ)/K := by
  have hc : (squareMultipleSet N K).card ≤
      ∑ b ∈ Finset.Icc K N, N/(b^2) := by
    rw [squareMultipleSet_eq_union]
    calc
      _ ≤ ∑ b ∈ Finset.Icc K N,
          ((Finset.Icc 1 N).filter (fun n => b^2 ∣ n)).card :=
        Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl (fun b _ => square_multiples_card N b)
  have hcr : ((squareMultipleSet N K).card : ℝ) ≤
      ∑ b ∈ Finset.Icc K N, ((N/(b^2) : ℕ) : ℝ) := by exact_mod_cast hc
  calc
    _ ≤ _ := hcr
    _ ≤ ∑ b ∈ Finset.Icc K N, (N : ℝ)/(b : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro b _
      exact_mod_cast (Nat.cast_div_le (m := N) (n := b^2) :
        ((N/(b^2) : ℕ) : ℝ) ≤ (N : ℝ)/(b^2 : ℕ))
    _ = (N : ℝ) * ∑ b ∈ Finset.Icc K N, 1/(b : ℝ)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ (N : ℝ) * (2/(K : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (paper_finite_inverse_square_tail_le_two_div hK (Finset.Icc K N)
          (fun _ hb => (Finset.mem_Icc.mp hb).1)) (Nat.cast_nonneg N)
    _ = _ := by ring

theorem squareCorrectionSet_subset (s : Shell) (N K : ℕ)
    (hK : (K : ℝ)^16 ≤ s.left*N) :
    squareCorrectionSet s N ⊆ squareMultipleSet N K := by
  intro n hn
  obtain ⟨hnrange, hnShell, p, hp, hnp, hsq⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Ico.mp hnrange
  have hkpn : (K : ℝ)^16 ≤ (p : ℝ)^16 := by
    have hnpR : (n : ℝ) ≤ (p : ℝ)^16 := by exact_mod_cast hnp
    exact hK.trans (hnShell.1.le.trans hnpR)
  have hkpR : (K : ℝ) ≤ p :=
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg K) (Nat.cast_nonneg p) (by decide : 16 ≠ 0)).mp hkpn
  have hkp : K ≤ p := by exact_mod_cast hkpR
  have hpn : p ≤ n := Nat.le_of_dvd (by omega)
    ((dvd_mul_right p p).trans (by simpa only [pow_two] using hsq))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnlo, by omega⟩,
    p, Finset.mem_Icc.mpr ⟨hkp, by omega⟩, hsq⟩

theorem squareCorrectionSet_card_le (s : Shell) (N K : ℕ) (hKpos : 0 < K)
    (hK : (K : ℝ)^16 ≤ s.left*N) :
    ((squareCorrectionSet s N).card : ℝ) ≤ 2*(N : ℝ)/K := by
  have hc := Finset.card_le_card (squareCorrectionSet_subset s N K hK)
  exact (show ((squareCorrectionSet s N).card : ℝ) ≤ (squareMultipleSet N K).card by
    exact_mod_cast hc).trans (squareMultipleSet_card_le N K hKpos)

end GoldbachChowla
