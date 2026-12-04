import GoldbachChowla.Certificate.FastCheckerThree

/-! Proved fixed-four-coordinate evaluation of the actual integer checker. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace GoldbachChowla.Certificate

def indexSubsetsFour : List (Finset ℕ) :=
  [{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]

theorem indexSubsetsFour_nodup : indexSubsetsFour.Nodup := by decide +kernel

theorem properSubsets_four : properSubsets 4 =
    {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  decide +kernel

theorem properSubsets_four_list : properSubsets 4 = indexSubsetsFour.toFinset := by
  decide +kernel

theorem sum_properSubsets_four {α : Type*} [AddCommMonoid α]
    (f : Finset ℕ → α) :
    (∑ s ∈ properSubsets 4, f s) =
      f {0} + (f {1} + (f {2} + (f {3} + (f {0, 1} + (f {0, 2} + (f {0, 3} + (f {1, 2} + (f {1, 3} + (f {2, 3} + (f {0, 1, 2} + (f {0, 1, 3} + (f {0, 2, 3} + (f {1, 2, 3}))))))))))))) := by
  rw [properSubsets_four_list, List.sum_toFinset f indexSubsetsFour_nodup]
  simp only [indexSubsetsFour, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]

def fastSingletonFour (n a b c d : ℕ) : ℕ :=
  fastBelow n a + fastBelow n b + fastBelow n c + fastBelow n d

def fastPairsFour (n a b c d A B C D : ℕ) : ℕ :=
  fastPair n a b A B +
    fastPair n a c A C +
    fastPair n a d A D +
    fastPair n b c B C +
    fastPair n b d B D +
    fastPair n c d C D

def fastTriplesFour (n a b c d : ℕ) : ℕ :=
  fastBelow n (a + b + c) +
    fastBelow n (a + b + d) +
    fastBelow n (a + c + d) +
    fastBelow n (b + c + d)

def fastRejectedFour (n a b c d A B C D : ℕ) : Bool :=
  decide (fastBand n a A ∨ (fastBand n b B ∨ (fastBand n c C ∨ (fastBand n d D ∨ (fastBand n (a + b) (A + B) ∨ (fastBand n (a + c) (A + C) ∨ (fastBand n (a + d) (A + D) ∨ (fastBand n (b + c) (B + C) ∨ (fastBand n (b + d) (B + D) ∨ (fastBand n (c + d) (C + D) ∨ (fastBand n (a + b + c) (A + B + C) ∨ (fastBand n (a + b + d) (A + B + D) ∨ (fastBand n (a + c + d) (A + C + D) ∨ (fastBand n (b + c + d) (B + C + D)))))))))))))))

def fastRawFour (n a b c d A B C D : ℕ) : ℤ :=
  5 * ((fastSingletonFour n a b c d : ℤ) - 1) -
    fastPairsFour n a b c d A B C D + 16 * fastTriplesFour n a b c d

theorem singletonCount_four (n a b c d A B C D : ℕ) :
    singletonCount n ⟨[a, b, c, d], [A, B, C, D], d, D⟩ =
      fastSingletonFour n a b c d := by
  classical
  unfold singletonCount
  simp only [List.length_cons, List.length_nil]
  rw [Finset.card_filter, sum_properSubsets_four]
  simp [subsetBound, fastSingletonFour, fastBelow, Nat.add_assoc]

theorem tripleCount_four (n a b c d A B C D : ℕ) :
    tripleCount n ⟨[a, b, c, d], [A, B, C, D], d, D⟩ =
      fastTriplesFour n a b c d := by
  classical
  unfold tripleCount
  simp only [List.length_cons, List.length_nil]
  rw [Finset.card_filter, sum_properSubsets_four]
  simp [subsetBound, fastTriplesFour, fastBelow, Nat.add_assoc]

theorem pairCredit_four (n a b c d A B C D : ℕ) :
    pairCredit n ⟨[a, b, c, d], [A, B, C, D], d, D⟩ =
      fastPairsFour n a b c d A B C D := by
  classical
  unfold pairCredit
  simp only [List.length_cons, List.length_nil]
  rw [sum_properSubsets_four]
  simp [subsetBound, Finset.filter_nonempty_iff,
    fastPairsFour, fastPair, Nat.add_assoc]

theorem rejected_four (n a b c d A B C D : ℕ) :
    rejected n ⟨[a, b, c, d], [A, B, C, D], d, D⟩ =
      fastRejectedFour n a b c d A B C D := by
  classical
  simp [rejected, properSubsets_four, subsetBound, Finset.filter_nonempty_iff,
    fastRejectedFour, fastBand, Nat.add_assoc]

theorem rawCharge_four (n a b c d A B C D : ℕ) :
    rawCharge n ⟨[a, b, c, d], [A, B, C, D], d, D⟩ =
      fastRawFour n a b c d A B C D := by
  simp [rawCharge, singletonCount_four, pairCredit_four, tripleCount_four, fastRawFour]

def fastCellChargeFour (n a b c : ℕ) : ℕ :=
  let hi := n - (a + b + c)
  let lo := max c (hi - 3)
  if ¬ (a ≤ b ∧ a ≤ c ∧ b ≤ c) ∨ hi ≤ lo ∨
      fastRejectedFour n a b c lo (a + 1) (b + 1) (c + 1) hi then 0
  else
    let cap := min (fastRawFour n a b c lo (a + 1) (b + 1) (c + 1) hi).toNat
      (if 16 * hi ≤ 9 * n then 9 else 20)
    ceilDiv (scale * n * cap) (5 * (a * b * c * lo))

/-- True equality to the original checker, with no side conditions. -/
theorem cellCharge_four_eq_fast (n a b c : ℕ) :
    cellCharge n [a, b, c] = fastCellChargeFour n a b c := by
  simp [cellCharge, cellBounds, fastCellChargeFour, cappedCharge,
    rawCharge_four, rejected_four, Nat.add_assoc, Nat.mul_assoc]

end GoldbachChowla.Certificate

