import GoldbachChowla.Certificate.IntegerChecker
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A proved fixed-dimension implementation of the actual three-coordinate
checker. All subset enumeration is eliminated from the fast evaluator. -/

set_option autoImplicit false
open scoped BigOperators

namespace GoldbachChowla.Certificate

theorem properSubsets_three :
    properSubsets 3 = {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} := by
  decide +kernel

def indexSubsetsThree : List (Finset ℕ) :=
  [{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}]

theorem indexSubsetsThree_nodup : indexSubsetsThree.Nodup := by decide +kernel

theorem properSubsets_three_list : properSubsets 3 = indexSubsetsThree.toFinset := by
  decide +kernel

theorem sum_properSubsets_three {α : Type*} [AddCommMonoid α]
    (f : Finset ℕ → α) :
    (∑ s ∈ properSubsets 3, f s) =
      f {0} + (f {1} + (f {2} + (f {0, 1} + (f {0, 2} + f {1, 2})))) := by
  rw [properSubsets_three_list, List.sum_toFinset f indexSubsetsThree_nodup]
  simp only [indexSubsetsThree, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

abbrev fastBand (n l h : ℕ) : Prop := 7 * n ≤ 16 * l ∧ 16 * h ≤ 9 * n

def fastBelow (n l : ℕ) : ℕ := if 16 * l < 7 * n then 1 else 0

def fastPair (n a b A B : ℕ) : ℕ :=
  if 16 * (A + B) ≤ 7 * n then
    if n ≤ 4 * a ∨ n ≤ 4 * b then 5 else 2
  else 0

def fastSingletonThree (n a b c : ℕ) : ℕ :=
  fastBelow n a + fastBelow n b + fastBelow n c

def fastPairsThree (n a b c A B C : ℕ) : ℕ :=
  fastPair n a b A B + fastPair n a c A C + fastPair n b c B C

def fastRejectedThree (n a b c A B C : ℕ) : Bool :=
  decide (fastBand n a A ∨ fastBand n b B ∨ fastBand n c C ∨
    fastBand n (a + b) (A + B) ∨ fastBand n (a + c) (A + C) ∨
    fastBand n (b + c) (B + C))

def fastRawThree (n a b c A B C : ℕ) : ℤ :=
  5 * ((fastSingletonThree n a b c : ℤ) - 1) - fastPairsThree n a b c A B C

theorem singletonCount_three (n a b c A B C : ℕ) :
    singletonCount n ⟨[a, b, c], [A, B, C], c, C⟩ =
      fastSingletonThree n a b c := by
  classical
  unfold singletonCount
  simp only [List.length_cons, List.length_nil]
  rw [Finset.card_filter, sum_properSubsets_three]
  simp [subsetBound,
    fastSingletonThree, fastBelow, Nat.add_assoc]

theorem tripleCount_three (n a b c A B C : ℕ) :
    tripleCount n ⟨[a, b, c], [A, B, C], c, C⟩ = 0 := by
  classical
  unfold tripleCount
  simp only [List.length_cons, List.length_nil]
  rw [Finset.card_filter, sum_properSubsets_three]
  simp

theorem pairCredit_three (n a b c A B C : ℕ) :
    pairCredit n ⟨[a, b, c], [A, B, C], c, C⟩ =
      fastPairsThree n a b c A B C := by
  classical
  unfold pairCredit
  simp only [List.length_cons, List.length_nil]
  rw [sum_properSubsets_three]
  simp [subsetBound, Finset.filter_nonempty_iff,
    fastPairsThree, fastPair, Nat.add_assoc]

theorem rejected_three (n a b c A B C : ℕ) :
    rejected n ⟨[a, b, c], [A, B, C], c, C⟩ =
      fastRejectedThree n a b c A B C := by
  classical
  simp [rejected, properSubsets_three, subsetBound, Finset.filter_nonempty_iff,
    fastRejectedThree, fastBand]

theorem rawCharge_three (n a b c A B C : ℕ) :
    rawCharge n ⟨[a, b, c], [A, B, C], c, C⟩ =
      fastRawThree n a b c A B C := by
  simp [rawCharge, singletonCount_three, pairCredit_three, tripleCount_three, fastRawThree]

def fastCellChargeThree (n a b : ℕ) : ℕ :=
  let hi := n - (a + b)
  let lo := max b (hi - 2)
  if ¬ a ≤ b ∨ hi ≤ lo ∨ fastRejectedThree n a b lo (a + 1) (b + 1) hi then 0
  else
    let cap := min (fastRawThree n a b lo (a + 1) (b + 1) hi).toNat
      (if 9 * n ≤ 16 * lo then 3 else 10)
    ceilDiv (scale * n * cap) (5 * (a * b * lo))

/-- Exact equality to the original checker, for arbitrary natural inputs. -/
theorem cellCharge_three_eq_fast (n a b : ℕ) :
    cellCharge n [a, b] = fastCellChargeThree n a b := by
  simp [cellCharge, cellBounds, fastCellChargeThree, cappedCharge,
    rawCharge_three, rejected_three, Nat.mul_assoc]

end GoldbachChowla.Certificate
