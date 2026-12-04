import GoldbachChowla.Analytic.WheelBudgetError

/-! Exact endpoint representation of the actual prime shell count. Both
endpoints use floors; the left endpoint is excluded and the right included.
No distribution estimate is used in this identity. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def primeProgressionPrefixCount (x q a : ℕ) : ℕ :=
  ((Finset.range (x+1)).filter (fun p => p.Prime ∧ Nat.ModEq q p a)).card

theorem wheelPrimeProgressionCount_eq_endpoints (s : Shell) (N d : ℕ)
    (hN : 0 < N) :
    wheelPrimeProgressionCount s N d =
      (primeProgressionPrefixCount ⌊s.right*N⌋₊ d N : ℝ) -
        (primeProgressionPrefixCount ⌊s.left*N⌋₊ d N : ℝ) := by
  let A := (Finset.range (⌊s.right*N⌋₊+1)).filter
    (fun p => p.Prime ∧ Nat.ModEq d p N)
  let B := (Finset.range (⌊s.left*N⌋₊+1)).filter
    (fun p => p.Prime ∧ Nat.ModEq d p N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hleft : 0 ≤ s.left*N := (mul_pos s.left_pos hNr).le
  have hright : 0 ≤ s.right*N := by
    have := s.left_lt_right
    nlinarith [s.left_pos]
  have hfloor : ⌊s.left*N⌋₊ ≤ ⌊s.right*N⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right s.left_lt_right.le hNr.le)
  have hsub : B ⊆ A := by
    intro p hp
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega), hc⟩
  have hset : A \ B = (Finset.Ico 1 N).filter
      (fun p => p.Prime ∧ shellMem s N p ∧ Nat.ModEq d p N) := by
    ext p
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hp, hprime, hmod⟩, hnot⟩
      have hpl : ¬p ≤ ⌊s.left*N⌋₊ := by
        intro hpl
        exact hnot ⟨hpl,hprime,hmod⟩
      have hshell : shellMem s N p := by
        constructor
        · exact lt_of_not_ge (fun h => hpl ((Nat.le_floor_iff hleft).mpr h))
        · exact (Nat.le_floor_iff hright).mp hp
      exact ⟨⟨hprime.one_lt.le,shellMem_lt_target s hN hshell⟩,hprime,hshell,hmod⟩
    · rintro ⟨⟨_,_⟩,hprime,hshell,hmod⟩
      refine ⟨⟨(Nat.le_floor_iff hright).mpr hshell.2,hprime,hmod⟩,?_⟩
      rintro ⟨hpl,_,_⟩
      exact (not_le_of_gt hshell.1) ((Nat.le_floor_iff hleft).mp hpl)
  have hcount : wheelPrimeProgressionCount s N d = ((A \ B).card : ℝ) := by
    rw [hset]
    simp only [wheelPrimeProgressionCount, Finset.sum_filter,
      Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;>
      by_cases hs : shellMem s N p ∧ Nat.ModEq d p N <;> simp [hp,hs]
  rw [hcount, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rfl

theorem wheelPrimeProgressionCount_error_le_prefix (s : Shell) (N d : ℕ)
    (hN : 0 < N) (F : ℕ → ℝ) (E : ℝ)
    (hprefix : ∀ x ≤ N,
      |(primeProgressionPrefixCount x d N : ℝ)-F x/(d.totient : ℝ)| ≤ E) :
    |wheelPrimeProgressionCount s N d -
      (F ⌊s.right*N⌋₊-F ⌊s.left*N⌋₊)/(d.totient : ℝ)| ≤ 2*E := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : ⌊s.left*N⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left hNr.le (s.left_lt_right.trans s.right_lt_one).le
  have hr : ⌊s.right*N⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left hNr.le s.right_lt_one.le
  rw [wheelPrimeProgressionCount_eq_endpoints s N d hN]
  calc
    _ = |((primeProgressionPrefixCount ⌊s.right*N⌋₊ d N : ℝ) -
          F ⌊s.right*N⌋₊/(d.totient : ℝ)) -
        ((primeProgressionPrefixCount ⌊s.left*N⌋₊ d N : ℝ) -
          F ⌊s.left*N⌋₊/(d.totient : ℝ))| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ E+E := add_le_add (hprefix _ hr) (hprefix _ hl)
    _ = _ := by ring

theorem wheelProgressionErrorSum_le_prefix (s : Shell) (a N r Q : ℕ)
    (hN : 0 < N) (F E : ℕ → ℝ)
    (hE : ∀ d ∈ Finset.Icc 1 Q, 0 ≤ E d)
    (hQ : ∀ d ∈ (wheelModulus a N).divisors,
      d.Coprime N → ArithmeticFunction.cardDistinctFactors d ≤ r → d ≤ Q)
    (hprefix : ∀ d ∈ Finset.Icc 1 Q, d.Coprime N → ∀ x ≤ N,
      |(primeProgressionPrefixCount x d N : ℝ)-F x/(d.totient : ℝ)| ≤ E d) :
    wheelProgressionErrorSum s a N r (F ⌊s.right*N⌋₊-F ⌊s.left*N⌋₊) ≤
      2 * ∑ d ∈ Finset.Icc 1 Q, E d := by
  let D := (wheelModulus a N).divisors.filter
    (fun d => d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r)
  have hsub : D ⊆ Finset.Icc 1 Q := by
    intro d hd
    obtain ⟨hd,hcop,hord⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hQ d hd hcop hord⟩
  have hsum : wheelProgressionErrorSum s a N r
      (F ⌊s.right*N⌋₊-F ⌊s.left*N⌋₊) ≤ ∑ d ∈ D, 2*E d := by
    unfold wheelProgressionErrorSum
    rw [show (∑ d ∈ D, 2*E d) = ∑ d ∈ (wheelModulus a N).divisors,
        if d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r then 2*E d else 0
        from Finset.sum_filter _ _]
    apply Finset.sum_le_sum
    intro d hd
    by_cases h : d.Coprime N ∧ ArithmeticFunction.cardDistinctFactors d ≤ r
    · simp only [if_pos h]
      have hdD : d ∈ D := Finset.mem_filter.mpr ⟨hd,h⟩
      exact wheelPrimeProgressionCount_error_le_prefix s N d hN F (E d)
        (hprefix d (hsub hdD) h.1)
    · simp only [if_neg h, le_refl]
  calc
    _ ≤ ∑ d ∈ D, 2*E d := hsum
    _ ≤ ∑ d ∈ Finset.Icc 1 Q, 2*E d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      exact mul_nonneg (by norm_num) (hE d hd)
    _ = _ := (Finset.mul_sum _ _ _).symm

end GoldbachChowla
