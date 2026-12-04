import GoldbachChowla.Certificate.FastCheckerThree

/-! Proved fixed-five-coordinate evaluation of the actual integer checker.
The executable fast checker contains only explicit integer arithmetic. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace GoldbachChowla.Certificate

def indexSubsetsFive : List (Finset ℕ) :=
  [{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}]

theorem indexSubsetsFive_nodup : indexSubsetsFive.Nodup := by decide +kernel

theorem properSubsets_five : properSubsets 5 =
    {{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}} := by
  decide +kernel

theorem properSubsets_five_list : properSubsets 5 = indexSubsetsFive.toFinset := by
  decide +kernel

theorem sum_properSubsets_five {α : Type*} [AddCommMonoid α]
    (f : Finset ℕ → α) :
    (∑ s ∈ properSubsets 5, f s) =
      f {0} + (f {1} + (f {2} + (f {3} + (f {4} + (f {0, 1} + (f {0, 2} + (f {0, 3} + (f {0, 4} + (f {1, 2} + (f {1, 3} + (f {1, 4} + (f {2, 3} + (f {2, 4} + (f {3, 4} + (f {0, 1, 2} + (f {0, 1, 3} + (f {0, 1, 4} + (f {0, 2, 3} + (f {0, 2, 4} + (f {0, 3, 4} + (f {1, 2, 3} + (f {1, 2, 4} + (f {1, 3, 4} + (f {2, 3, 4} + (f {0, 1, 2, 3} + (f {0, 1, 2, 4} + (f {0, 1, 3, 4} + (f {0, 2, 3, 4} + (f {1, 2, 3, 4}))))))))))))))))))))))))))))) := by
  rw [properSubsets_five_list, List.sum_toFinset f indexSubsetsFive_nodup]
  simp only [indexSubsetsFive, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

def fastSingletonFive (n a b c d e : ℕ) : ℕ :=
  fastBelow n a + fastBelow n b + fastBelow n c + fastBelow n d + fastBelow n e

def fastPairsFive (n a b c d e A B C D E : ℕ) : ℕ :=
  fastPair n a b A B +
    fastPair n a c A C +
    fastPair n a d A D +
    fastPair n a e A E +
    fastPair n b c B C +
    fastPair n b d B D +
    fastPair n b e B E +
    fastPair n c d C D +
    fastPair n c e C E +
    fastPair n d e D E

def fastTriplesFive (n a b c d e : ℕ) : ℕ :=
  fastBelow n (a + b + c) +
    fastBelow n (a + b + d) +
    fastBelow n (a + b + e) +
    fastBelow n (a + c + d) +
    fastBelow n (a + c + e) +
    fastBelow n (a + d + e) +
    fastBelow n (b + c + d) +
    fastBelow n (b + c + e) +
    fastBelow n (b + d + e) +
    fastBelow n (c + d + e)

def fastRejectedFive (n a b c d e A B C D E : ℕ) : Bool :=
  decide (fastBand n a A ∨ (fastBand n b B ∨ (fastBand n c C ∨ (fastBand n d D ∨ (fastBand n e E ∨ (fastBand n (a + b) (A + B) ∨ (fastBand n (a + c) (A + C) ∨ (fastBand n (a + d) (A + D) ∨ (fastBand n (a + e) (A + E) ∨ (fastBand n (b + c) (B + C) ∨ (fastBand n (b + d) (B + D) ∨ (fastBand n (b + e) (B + E) ∨ (fastBand n (c + d) (C + D) ∨ (fastBand n (c + e) (C + E) ∨ (fastBand n (d + e) (D + E) ∨ (fastBand n (a + b + c) (A + B + C) ∨ (fastBand n (a + b + d) (A + B + D) ∨ (fastBand n (a + b + e) (A + B + E) ∨ (fastBand n (a + c + d) (A + C + D) ∨ (fastBand n (a + c + e) (A + C + E) ∨ (fastBand n (a + d + e) (A + D + E) ∨ (fastBand n (b + c + d) (B + C + D) ∨ (fastBand n (b + c + e) (B + C + E) ∨ (fastBand n (b + d + e) (B + D + E) ∨ (fastBand n (c + d + e) (C + D + E) ∨ (fastBand n (a + b + c + d) (A + B + C + D) ∨ (fastBand n (a + b + c + e) (A + B + C + E) ∨ (fastBand n (a + b + d + e) (A + B + D + E) ∨ (fastBand n (a + c + d + e) (A + C + D + E) ∨ (fastBand n (b + c + d + e) (B + C + D + E)))))))))))))))))))))))))))))))

def fastRawFive (n a b c d e A B C D E : ℕ) : ℤ :=
  5 * ((fastSingletonFive n a b c d e : ℤ) - 1) -
    fastPairsFive n a b c d e A B C D E + 16 * fastTriplesFive n a b c d e

theorem singletonCount_five (n a b c d e A B C D E : ℕ) :
    singletonCount n ⟨[a, b, c, d, e], [A, B, C, D, E], e, E⟩ =
      fastSingletonFive n a b c d e := by
  classical
  unfold singletonCount
  simp only [List.length_cons, List.length_nil]
  rw [Finset.card_filter, sum_properSubsets_five]
  simp [subsetBound, fastSingletonFive, fastBelow, Nat.add_assoc]

theorem tripleCount_five (n a b c d e A B C D E : ℕ) :
    tripleCount n ⟨[a, b, c, d, e], [A, B, C, D, E], e, E⟩ =
      fastTriplesFive n a b c d e := by
  classical
  unfold tripleCount
  simp only [List.length_cons, List.length_nil]
  rw [Finset.card_filter, sum_properSubsets_five]
  simp [subsetBound, fastTriplesFive, fastBelow, Nat.add_assoc]

theorem pairCredit_five (n a b c d e A B C D E : ℕ) :
    pairCredit n ⟨[a, b, c, d, e], [A, B, C, D, E], e, E⟩ =
      fastPairsFive n a b c d e A B C D E := by
  classical
  unfold pairCredit
  simp only [List.length_cons, List.length_nil]
  rw [sum_properSubsets_five]
  simp [subsetBound, Finset.filter_nonempty_iff,
    fastPairsFive, fastPair, Nat.add_assoc]

theorem rejected_five (n a b c d e A B C D E : ℕ) :
    rejected n ⟨[a, b, c, d, e], [A, B, C, D, E], e, E⟩ =
      fastRejectedFive n a b c d e A B C D E := by
  classical
  simp [rejected, properSubsets_five, subsetBound, Finset.filter_nonempty_iff,
    fastRejectedFive, fastBand, Nat.add_assoc]

theorem rawCharge_five (n a b c d e A B C D E : ℕ) :
    rawCharge n ⟨[a, b, c, d, e], [A, B, C, D, E], e, E⟩ =
      fastRawFive n a b c d e A B C D E := by
  simp [rawCharge, singletonCount_five, pairCredit_five, tripleCount_five, fastRawFive]

def fastCellChargeFive (n a b c d : ℕ) : ℕ :=
  let hi := n - (a + b + c + d)
  let lo := max d (hi - 4)
  if ¬ (a ≤ b ∧ a ≤ c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d ∧ c ≤ d) ∨ hi ≤ lo ∨
      fastRejectedFive n a b c d lo (a + 1) (b + 1) (c + 1) (d + 1) hi then 0
  else
    ceilDiv (scale * n * (fastRawFive n a b c d lo
      (a + 1) (b + 1) (c + 1) (d + 1) hi).toNat) (5 * (a * b * c * d * lo))

/-- True equality to the original checker, with no side conditions. -/
theorem cellCharge_five_eq_fast (n a b c d : ℕ) :
    cellCharge n [a, b, c, d] = fastCellChargeFive n a b c d := by
  simp [cellCharge, cellBounds, fastCellChargeFive, cappedCharge,
    rawCharge_five, rejected_five, Nat.add_assoc, Nat.mul_assoc]

end GoldbachChowla.Certificate

