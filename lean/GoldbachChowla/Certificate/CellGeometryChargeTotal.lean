import GoldbachChowla.Certificate.CellGeometryCharge
import GoldbachChowla.Certificate.IndexSubsetSum

/-! Summing the actual integer checker's subset charges.  The index-subset
identity retains repeated coordinate values, and only the proved zero full
weight and the exact empty weight are removed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.Certificate

theorem indexSelection_empty (U : List ℝ) : indexSelection U ∅ = [] := by
  simp [indexSelection, selectedFinIndices]

theorem indexSelection_full (U : List ℝ) :
    indexSelection U (Finset.range U.length) = U := by
  simp [indexSelection, selectedFinIndices]

theorem explicitWeight_full_eq_zero (U : List ℝ) (hU : WeightH U) :
    explicitWeight U = 0 := by
  apply explicitWeight_zero_of_not_low
  unfold WeightLow weightTheta
  rw [coagulationRegion_sum hU.1]
  norm_num

theorem indexSubsetSum_eq_one_add_proper (U : List ℝ) (hU : WeightH U) :
    indexSubsetSum U = 1 +
      ∑ s ∈ properSubsets U.length, explicitWeight (indexSelection U s) := by
  rw [indexSubsetSum_eq_powerset U]
  have hsub : insert ∅ (properSubsets U.length) ⊆ (Finset.range U.length).powerset := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · simp
    · exact (Finset.mem_filter.mp hs).1
  have hsum : (∑ s ∈ insert ∅ (properSubsets U.length),
      explicitWeight (indexSelection U s)) =
      ∑ s ∈ (Finset.range U.length).powerset, explicitWeight (indexSelection U s) := by
    apply Finset.sum_subset hsub
    intro s hs hnot
    have hs0 : s ≠ ∅ := by
      intro hz
      exact hnot (by simp [hz])
    have hscard : U.length ≤ s.card := by
      by_contra hlt
      apply hnot
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨hs, Finset.nonempty_iff_ne_empty.mpr hs0, by omega⟩
    have hfull : s = Finset.range U.length :=
      Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hs) (by simpa using hscard)
    rw [hfull, indexSelection_full, explicitWeight_full_eq_zero U hU]
  rw [← hsum, Finset.sum_insert]
  · rw [indexSelection_empty, explicitWeight_empty]
  · simp [properSubsets]

/-- The literal three contributions in `rawCharge` bound every nonempty
proper index-subset weight, including subsets of cardinality at least four. -/
theorem proper_subset_charge_bound (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u)
    (hcell : CellEncloses n b U) (s : Finset ℕ) (hs : s ∈ properSubsets U.length) :
    -5*explicitWeight (indexSelection U s) ≤
      (if s.card = 1 ∧ 16*subsetBound b.lows s < 7*n then (5 : ℝ) else 0) -
      (if s.card = 2 ∧ 16*subsetBound b.highs s ≤ 7*n then
        if (s.filter (fun i => n ≤ 4*b.lows.getD i 0)).Nonempty then (5 : ℝ) else 2
        else 0) +
      (if s.card = 3 ∧ 16*subsetBound b.lows s < 7*n then (16 : ℝ) else 0) := by
  have hsub := properSubsets_subset_range U.length hs
  by_cases h1 : s.card = 1
  · simpa [h1] using singleton_charge_bound n hn b U hU hlarge hcell s hsub h1
  by_cases h2 : s.card = 2
  · have hpair := pair_credit_bound n hn b U hU hlarge hcell s hsub h2
    simp only [h2, show ¬ (2 : ℕ) = 1 by decide, show ¬ (2 : ℕ) = 3 by decide,
      false_and, true_and, if_false, zero_sub, add_zero] at hpair ⊢
    linarith
  by_cases h3 : s.card = 3
  · simpa [h3] using triple_charge_bound n hn b U hU hlarge hcell s hsub h3
  have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.mem_filter.mp hs).2.1
  have hlen : 4 ≤ (indexSelection U s).length := by
    rw [indexSelection_length U s hsub]
    omega
  rw [explicitWeight_zero_of_large_length_ge_four (selected_large U hlarge s) hlen]
  simp [h1, h2, h3]

theorem singleton_summands_eq (n : ℕ) (b : CellBounds) :
    (∑ s ∈ properSubsets b.lows.length,
      if s.card = 1 ∧ 16*subsetBound b.lows s < 7*n then (5 : ℝ) else 0) =
      5*(singletonCount n b : ℝ) := by
  rw [← Finset.sum_filter]
  simp [singletonCount, mul_comm]

theorem triple_summands_eq (n : ℕ) (b : CellBounds) :
    (∑ s ∈ properSubsets b.lows.length,
      if s.card = 3 ∧ 16*subsetBound b.lows s < 7*n then (16 : ℝ) else 0) =
      16*(tripleCount n b : ℝ) := by
  rw [← Finset.sum_filter]
  simp [tripleCount, mul_comm]

theorem pair_summands_eq (n : ℕ) (b : CellBounds) :
    (∑ s ∈ properSubsets b.lows.length,
      if s.card = 2 ∧ 16*subsetBound b.highs s ≤ 7*n then
        if (s.filter (fun i => n ≤ 4*b.lows.getD i 0)).Nonempty then (5 : ℝ) else 2
      else 0) = (pairCredit n b : ℝ) := by
  simp only [pairCredit, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> norm_num

theorem rawCharge_cast (n : ℕ) (b : CellBounds) :
    (rawCharge n b : ℝ) = 5*(singletonCount n b : ℝ)-5-
      (pairCredit n b : ℝ)+16*(tripleCount n b : ℝ) := by
  simp only [rawCharge, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one]
  ring

/-- The actual checker's signed integer charge bounds the actual convolution. -/
theorem actual_weight_le_rawCharge (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u)
    (hcell : CellEncloses n b U) :
    -5*indexSubsetSum U ≤ (rawCharge n b : ℝ) := by
  have hsum := Finset.sum_le_sum (fun s hs =>
    proper_subset_charge_bound n hn b U hU hlarge hcell s hs)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [← hcell.lows_length, singleton_summands_eq, pair_summands_eq,
    triple_summands_eq] at hsum
  rw [indexSubsetSum_eq_one_add_proper U hU, rawCharge_cast]
  rw [← hcell.lows_length]
  linarith

/-- Taking `Int.toNat` is an outward enlargement, with no sign hypothesis
on the checker's intermediate signed charge. -/
theorem actual_weight_le_rawCharge_toNat (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u)
    (hcell : CellEncloses n b U) :
    -5*indexSubsetSum U ≤ ((rawCharge n b).toNat : ℝ) := by
  apply (actual_weight_le_rawCharge n hn b U hU hlarge hcell).trans
  have h : rawCharge n b ≤ ((rawCharge n b).toNat : ℤ) := by omega
  exact_mod_cast h

end GoldbachChowla.Certificate
