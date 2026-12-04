import GoldbachChowla.Certificate.CellGeometryFloor
import GoldbachChowla.Weight.SignHigherCommon

/-! Single-index-subset charging inequalities for the actual checker.
The remaining total-sum reindexing is separate from these pointwise facts. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.Certificate

theorem indexSelection_length (U : List ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) : (indexSelection U s).length = s.card := by
  have hcard : (selectedFinIndices U s).toFinset.card = s.card := by
    apply Finset.card_bij (fun (i : Fin U.length) _ => (i : ℕ))
    · intro i hi
      exact (mem_selectedFinIndices U s i).mp (List.mem_toFinset.mp hi)
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro i hi
      have hil : i < U.length := Finset.mem_range.mp (hs hi)
      exact ⟨⟨i, hil⟩, List.mem_toFinset.mpr
        ((mem_selectedFinIndices U s ⟨i, hil⟩).mpr hi), rfl⟩
  calc
    _ = (selectedFinIndices U s).length := by simp [indexSelection]
    _ = (selectedFinIndices U s).toFinset.card :=
      (List.toFinset_card_of_nodup (selectedFinIndices_nodup U s)).symm
    _ = s.card := hcard

theorem selected_weightZ (U : List ℝ) (hU : WeightH U) (s : Finset ℕ) :
    WeightZ (indexSelection U s) :=
  weightZ_sublist (weightZ_of_coagulation hU.1) (indexSelection_sublist U s)

theorem selected_rough (U : List ℝ) (hU : WeightH U) (s : Finset ℕ) :
    ∀ v ∈ indexSelection U s, weightNu ≤ v := by
  intro v hv
  exact hU.2.1 v ((indexSelection_sublist U s).subset hv)

theorem selected_large (U : List ℝ) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u) (s : Finset ℕ) :
    ∀ v ∈ indexSelection U s, (1/8 : ℝ) < v := by
  intro v hv
  exact hlarge v ((indexSelection_sublist U s).subset hv)

theorem selected_weight_eq_base_of_low (U : List ℝ) (hU : WeightH U)
    (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u) (s : Finset ℕ)
    (hlow : WeightLow (indexSelection U s)) :
    explicitWeight (indexSelection U s) = weightBase (indexSelection U s) := by
  have hG : WeightG1 (indexSelection U s) :=
    ⟨selected_weightZ U hU s, selected_rough U hU s, hlow⟩
  rw [explicitWeight, if_pos hG,
    weightRaw_eq_base_of_all_large (selected_large U hlarge s)]

theorem selected_singleton_formula (U : List ℝ) (hU : WeightH U)
    (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) (hcard : s.card = 1) :
    explicitWeight (indexSelection U s) =
      if WeightLow (indexSelection U s) then -1 else 0 := by
  have hlen : (indexSelection U s).length = 1 := by rw [indexSelection_length U s hs, hcard]
  by_cases hl : WeightLow (indexSelection U s)
  · rw [if_pos hl, selected_weight_eq_base_of_low U hU hlarge s hl]
    simp [weightBase, hlen]
  · rw [if_neg hl]
    exact explicitWeight_zero_of_not_low hl

theorem selected_triple_formula (U : List ℝ) (hU : WeightH U)
    (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) (hcard : s.card = 3) :
    explicitWeight (indexSelection U s) =
      if WeightLow (indexSelection U s) then -16/5 else 0 := by
  have hlen : (indexSelection U s).length = 3 := by rw [indexSelection_length U s hs, hcard]
  by_cases hl : WeightLow (indexSelection U s)
  · rw [if_pos hl, selected_weight_eq_base_of_low U hU hlarge s hl]
    simp [weightBase, hlen]
  · rw [if_neg hl]
    exact explicitWeight_zero_of_not_low hl

theorem selected_pair_weight_lower_of_low (U : List ℝ) (hU : WeightH U)
    (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) (hcard : s.card = 2)
    (hlow : WeightLow (indexSelection U s)) :
    (2/5 : ℝ) ≤ explicitWeight (indexSelection U s) := by
  have hlen : (indexSelection U s).length = 2 := by rw [indexSelection_length U s hs, hcard]
  rw [selected_weight_eq_base_of_low U hU hlarge s hlow]
  unfold weightBase
  simp only [hlen, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    ↓reduceIte]
  split_ifs <;> norm_num

theorem selected_pair_weight_nonneg (U : List ℝ) (hU : WeightH U)
    (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) (hcard : s.card = 2) :
    0 ≤ explicitWeight (indexSelection U s) := by
  by_cases hl : WeightLow (indexSelection U s)
  · exact (by norm_num : (0 : ℝ) ≤ 2/5).trans
      (selected_pair_weight_lower_of_low U hU hlarge s hs hcard hl)
  · rw [explicitWeight_zero_of_not_low hl]

theorem actual_low_implies_lower_test (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hcell : CellEncloses n b U) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) (hlow : WeightLow (indexSelection U s)) :
    16*subsetBound b.lows s < 7*n := by
  have hlo := subsetBound_lower n b U hcell s hs
  unfold WeightLow weightTheta at hlow
  rw [indexSelection_sum U s hs] at hlow
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hstrict := mul_lt_mul_of_pos_left hlow hnR
  have hR : (16 : ℝ)*(subsetBound b.lows s : ℝ) < 7*n := by nlinarith
  exact_mod_cast hR

theorem upper_test_implies_actual_low (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hcell : CellEncloses n b U) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) (htest : 16*subsetBound b.highs s ≤ 7*n) :
    WeightLow (indexSelection U s) := by
  have hhi := subsetBound_upper n b U hcell s hs
  have hR : (16 : ℝ)*(subsetBound b.highs s : ℝ) ≤ 7*n := by exact_mod_cast htest
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : coordinateSubsum U s ≤ (7/16 : ℝ) := by
    apply (mul_le_mul_iff_right₀ hnR).mp
    nlinarith
  rcases low_or_high_of_coagulation hU.1 (indexSelection_sublist U s).subperm with hl | hh
  · exact hl
  · unfold WeightHigh at hh
    rw [indexSelection_sum U s hs] at hh
    linarith

theorem getD_mem_indexSelection (U : List ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) (i : ℕ) (hi : i ∈ s) :
    U.getD i 0 ∈ indexSelection U s := by
  have hil : i < U.length := Finset.mem_range.mp (hs hi)
  change U.getD i 0 ∈ (selectedFinIndices U s).map U.get
  refine List.mem_map.mpr ⟨⟨i, hil⟩, ?_, ?_⟩
  · exact (mem_selectedFinIndices U s ⟨i, hil⟩).mpr hi
  · rw [List.getD_eq_getElem U 0 hil]
    rfl

theorem lower_coordinate_test_implies_quarter (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hcell : CellEncloses n b U) (i : ℕ) (hi : i < U.length)
    (htest : n ≤ 4*b.lows.getD i 0) : (1/4 : ℝ) ≤ U.getD i 0 := by
  have hlo := hcell.lower i hi
  have hR : (n : ℝ) ≤ 4*(b.lows.getD i 0 : ℝ) := by exact_mod_cast htest
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hnR).mp
  nlinarith

theorem selected_pair_weight_eq_one_of_lower_test (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u)
    (hcell : CellEncloses n b U) (s : Finset ℕ) (hs : s ⊆ Finset.range U.length)
    (hcard : s.card = 2) (hlow : WeightLow (indexSelection U s))
    (hhit : (s.filter (fun i => n ≤ 4*b.lows.getD i 0)).Nonempty) :
    explicitWeight (indexSelection U s) = 1 := by
  obtain ⟨i, hi⟩ := hhit
  obtain ⟨his, hitest⟩ := Finset.mem_filter.mp hi
  have hquarter := lower_coordinate_test_implies_quarter n hn b U hcell i
    (Finset.mem_range.mp (hs his)) hitest
  have hnotall : ¬ ∀ v ∈ indexSelection U s, v < (1/4 : ℝ) := by
    intro hall
    have hv := hall _ (getD_mem_indexSelection U s hs i his)
    linarith
  have hlen : (indexSelection U s).length = 2 := by rw [indexSelection_length U s hs, hcard]
  rw [selected_weight_eq_base_of_low U hU hlarge s hlow]
  have hnotall' : ¬ ∀ v ∈ indexSelection U s, v < (4⁻¹ : ℝ) := by
    simpa only [one_div] using hnotall
  simp [weightBase, hlen, hnotall']

/-- Exact summand appearing in `singletonCount`; no surrogate charge is introduced. -/
theorem singleton_charge_bound (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u)
    (hcell : CellEncloses n b U) (s : Finset ℕ) (hs : s ⊆ Finset.range U.length)
    (hcard : s.card = 1) :
    -5*explicitWeight (indexSelection U s) ≤
      if s.card = 1 ∧ 16*subsetBound b.lows s < 7*n then (5 : ℝ) else 0 := by
  rw [selected_singleton_formula U hU hlarge s hs hcard]
  by_cases hl : WeightLow (indexSelection U s)
  · have ht := actual_low_implies_lower_test n hn b U hcell s hs hl
    simp [hl, hcard, ht]
  · simp only [if_neg hl, mul_zero]
    split_ifs <;> norm_num

/-- Exact summand appearing in `tripleCount`. -/
theorem triple_charge_bound (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u)
    (hcell : CellEncloses n b U) (s : Finset ℕ) (hs : s ⊆ Finset.range U.length)
    (hcard : s.card = 3) :
    -5*explicitWeight (indexSelection U s) ≤
      if s.card = 3 ∧ 16*subsetBound b.lows s < 7*n then (16 : ℝ) else 0 := by
  rw [selected_triple_formula U hU hlarge s hs hcard]
  by_cases hl : WeightLow (indexSelection U s)
  · have ht := actual_low_implies_lower_test n hn b U hcell s hs hl
    norm_num [hl, hcard, ht]
  · simp only [if_neg hl, mul_zero]
    split_ifs <;> norm_num

/-- Exact pair-credit summand, with the direction needed for subtracting it. -/
theorem pair_credit_bound (n : ℕ) (hn : 0 < n) (b : CellBounds)
    (U : List ℝ) (hU : WeightH U) (hlarge : ∀ u ∈ U, (1/8 : ℝ) < u)
    (hcell : CellEncloses n b U) (s : Finset ℕ) (hs : s ⊆ Finset.range U.length)
    (hcard : s.card = 2) :
    (if s.card = 2 ∧ 16*subsetBound b.highs s ≤ 7*n then
      if (s.filter (fun i => n ≤ 4*b.lows.getD i 0)).Nonempty then (5 : ℝ) else 2
      else 0) ≤ 5*explicitWeight (indexSelection U s) := by
  by_cases ht : s.card = 2 ∧ 16*subsetBound b.highs s ≤ 7*n
  · rw [if_pos ht]
    have hl := upper_test_implies_actual_low n hn b U hU hcell s hs ht.2
    by_cases hh : (s.filter (fun i => n ≤ 4*b.lows.getD i 0)).Nonempty
    · rw [if_pos hh, selected_pair_weight_eq_one_of_lower_test n hn b U hU hlarge hcell s hs hcard hl hh]
      norm_num
    · rw [if_neg hh]
      have h := selected_pair_weight_lower_of_low U hU hlarge s hs hcard hl
      linarith
  · rw [if_neg ht]
    have h := selected_pair_weight_nonneg U hU hlarge s hs hcard
    linarith

end GoldbachChowla.Certificate
