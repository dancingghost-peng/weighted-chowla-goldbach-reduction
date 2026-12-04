import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Finite Bonferroni inequalities. These are exact finite identities and
inequalities; no prime-distribution or analytic asymptotic is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

/-- The partial alternating binomial identity, including cutoffs beyond the
degree (where the binomial coefficient on the right is zero). -/
theorem partial_alternating_choose (n r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (n + 1).choose j) =
      (-1 : ℤ) ^ r * n.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

/-- The sum over subsets whose cardinalities do not exceed the cutoff. -/
def subsetBonferroni {α : Type*} (s : Finset α) (r : ℕ) : ℤ :=
  ∑ t ∈ s.powerset, if t.card ≤ r then (-1 : ℤ) ^ t.card else 0

theorem subsetBonferroni_eq_choose {α : Type*} (s : Finset α) (r : ℕ) :
    subsetBonferroni s r =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * s.card.choose j := by
  classical
  unfold subsetBonferroni
  rw [Finset.sum_powerset_apply_card (fun j => if j ≤ r then (-1 : ℤ) ^ j else 0)]
  simp only [nsmul_eq_mul, mul_ite, mul_zero]
  let f : ℕ → ℤ := fun j =>
    if j ≤ r then (s.card.choose j : ℤ) * (-1 : ℤ) ^ j else 0
  change (∑ j ∈ Finset.range (s.card + 1), f j) = _
  have hzero (j : ℕ) (hj : j ∈ Finset.range (r + 1)) :
      f j = (-1 : ℤ) ^ j * s.card.choose j := by
    dsimp [f]
    rw [if_pos (by have := Finset.mem_range.mp hj; omega), mul_comm]
  rw [← Finset.sum_congr rfl hzero]
  by_cases hr : r ≤ s.card
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hnot : ¬ j ≤ r := by
      have : r + 1 ≤ j := Nat.le_of_not_gt (fun hj' => hj (Finset.mem_range.mpr hj'))
      omega
    exact if_neg hnot
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have hlt : s.card < j := by
      have : s.card + 1 ≤ j := Nat.le_of_not_gt (fun hj' => hj (Finset.mem_range.mpr hj'))
      omega
    simp [f, Nat.choose_eq_zero_of_lt hlt]

theorem subsetBonferroni_empty {α : Type*} (r : ℕ) :
    subsetBonferroni (∅ : Finset α) r = 1 := by
  classical
  simp [subsetBonferroni]

theorem subsetBonferroni_nonempty_eq {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (r : ℕ) :
    subsetBonferroni s r = (-1 : ℤ) ^ r * (s.card - 1).choose r := by
  rw [subsetBonferroni_eq_choose]
  have hc : s.card = (s.card - 1) + 1 := by
    have := Finset.card_pos.mpr hs
    omega
  conv_lhs => rw [hc]
  exact partial_alternating_choose (s.card - 1) r

/-- Even truncations bound the empty-set indicator from above. -/
theorem subsetBonferroni_even_upper {α : Type*} [DecidableEq α] (s : Finset α)
    (r : ℕ) (hr : Even r) :
    (if s = ∅ then (1 : ℤ) else 0) ≤ subsetBonferroni s r := by
  classical
  by_cases hs : s = ∅
  · simp [hs, subsetBonferroni_empty]
  · rw [if_neg hs, subsetBonferroni_nonempty_eq s (Finset.nonempty_iff_ne_empty.mpr hs),
      hr.neg_one_pow, one_mul]
    exact Nat.cast_nonneg _

/-- Odd truncations bound the empty-set indicator from below. -/
theorem subsetBonferroni_odd_lower {α : Type*} [DecidableEq α] (s : Finset α)
    (r : ℕ) (hr : Odd r) :
    subsetBonferroni s r ≤ (if s = ∅ then (1 : ℤ) else 0) := by
  classical
  by_cases hs : s = ∅
  · simp [hs, subsetBonferroni_empty]
  · rw [if_neg hs, subsetBonferroni_nonempty_eq s (Finset.nonempty_iff_ne_empty.mpr hs),
      hr.neg_one_pow, neg_one_mul]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- The adjacent bounds used for the wheel indicator in the manuscript. -/
theorem subsetBonferroni_adjacent {α : Type*} [DecidableEq α] (s : Finset α)
    (r : ℕ) (hr : Even r) :
    subsetBonferroni s (r + 1) ≤ (if s = ∅ then (1 : ℤ) else 0) ∧
      (if s = ∅ then (1 : ℤ) else 0) ≤ subsetBonferroni s r := by
  exact ⟨subsetBonferroni_odd_lower s (r + 1) hr.add_one,
    subsetBonferroni_even_upper s r hr⟩

end GoldbachChowla
