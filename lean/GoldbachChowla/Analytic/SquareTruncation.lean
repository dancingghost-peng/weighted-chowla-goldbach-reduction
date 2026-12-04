import GoldbachChowla.Analytic.SquareExpansion

/-! Exact finite truncation of the square-divisor expansion.
Both retained and discarded roots are the genuine square-divisor roots
of a positive integer, with the original inclusive truncation endpoint. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def squareMoebiusTruncation (m B : ℕ) : ℝ :=
  ∑ b ∈ (m.divisors.filter (fun b => b ^ 2 ∣ m)).filter (fun b => b ≤ B), muR b

def squareRootsAbove (m B : ℕ) : Finset ℕ :=
  (m.divisors.filter (fun b => b ^ 2 ∣ m)).filter (fun b => B < b)

private theorem squareTruncation_abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem muR_sq_eq_squareMoebiusTruncation_add (m B : ℕ) (hm : 0 < m) :
    muR m ^ 2 = squareMoebiusTruncation m B + ∑ b ∈ squareRootsAbove m B, muR b := by
  rw [muR_sq_eq_sum_square_divisors m hm]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (m.divisors.filter (fun b => b ^ 2 ∣ m)) (fun b => b ≤ B) (fun b => muR b)
  simpa only [squareMoebiusTruncation, squareRootsAbove, not_le] using hsplit.symm

theorem muR_sq_sub_squareMoebiusTruncation_abs_le (m B : ℕ) (hm : 0 < m) :
    |muR m ^ 2 - squareMoebiusTruncation m B| ≤ (squareRootsAbove m B).card := by
  have heq : muR m ^ 2 - squareMoebiusTruncation m B =
      ∑ b ∈ squareRootsAbove m B, muR b := by
    rw [muR_sq_eq_squareMoebiusTruncation_add m B hm]
    ring
  rw [heq]
  calc
    _ ≤ ∑ b ∈ squareRootsAbove m B, |muR b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ squareRootsAbove m B, (1 : ℝ) :=
      Finset.sum_le_sum (fun b _ => squareTruncation_abs_muR_le_one b)
    _ = _ := by simp

theorem squareRootsAbove_eq_range (m B M : ℕ) (hm : 0 < m) (hmM : m ≤ M) :
    squareRootsAbove m B = (Finset.Icc (B + 1) M).filter (fun b => b ^ 2 ∣ m) := by
  ext b
  simp only [squareRootsAbove, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hbdiv, hsq⟩, hBb⟩
    exact ⟨⟨Nat.succ_le_of_lt hBb,
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hbdiv)).trans hmM⟩, hsq⟩
  · rintro ⟨⟨hBb, _⟩, hsq⟩
    refine ⟨⟨Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩, hsq⟩, Nat.lt_of_succ_le hBb⟩
    exact (dvd_pow_self b (by decide : 2 ≠ 0)).trans hsq

theorem squareMoebiusTruncation_eq_range (m B : ℕ) (hm : 0 < m) :
    squareMoebiusTruncation m B =
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b ^ 2 ∣ m), muR b := by
  have hset :
      (m.divisors.filter (fun b => b ^ 2 ∣ m)).filter (fun b => b ≤ B) =
        (Finset.Icc 1 B).filter (fun b => b ^ 2 ∣ m) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hbdiv, hsq⟩, hbB⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hbdiv, hbB⟩, hsq⟩
    · rintro ⟨⟨_, hbB⟩, hsq⟩
      refine ⟨⟨Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩, hsq⟩, hbB⟩
      exact (dvd_pow_self b (by decide : 2 ≠ 0)).trans hsq
  unfold squareMoebiusTruncation
  rw [hset]

end GoldbachChowla
