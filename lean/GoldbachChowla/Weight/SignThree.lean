import GoldbachChowla.Weight.Sign

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem explicitWeight_zero_of_not_low {U : List ℝ} (h : ¬WeightLow U) :
    explicitWeight U = 0 :=
  explicitWeight_eq_zero_of_not_memG1 (fun hG => h hG.2.2)

theorem explicitWeight_zero_of_sum_one {U : List ℝ} (h : U.sum = 1) :
    explicitWeight U = 0 := by
  apply explicitWeight_zero_of_not_low
  rw [WeightLow, h]
  norm_num [weightTheta]

theorem weightBase_pair_le_one (a b : ℝ) : weightBase [a, b] ≤ 1 := by
  classical
  simp only [weightBase, List.length_cons, List.length_nil]
  norm_num
  split_ifs <;> norm_num

theorem weightRaw_pair_of_large {a b : ℝ}
    (ha : 1 / 8 < a) (hb : 1 / 8 < b) :
    weightRaw [a, b] = weightBase [a, b] := by
  have ha' : (8 : ℝ)⁻¹ < a := by simpa only [one_div] using ha
  have hb' : (8 : ℝ)⁻¹ < b := by simpa only [one_div] using hb
  simp [weightRaw, weightSmallCoordinates, weightLargeCoordinates,
    List.filter_cons, ha', hb', not_le.mpr ha', not_le.mpr hb']

theorem explicitWeight_pair_le_one {a b : ℝ}
    (ha : 1 / 8 < a) (hb : 1 / 8 < b) : explicitWeight [a, b] ≤ 1 := by
  classical
  unfold explicitWeight
  split
  · rw [weightRaw_pair_of_large ha hb]
    exact weightBase_pair_le_one a b
  · norm_num

theorem indexSubsetSum_three_expand (a b c : ℝ) :
    indexSubsetSum [a, b, c] =
      1 + explicitWeight [a] + explicitWeight [b] + explicitWeight [c] +
      explicitWeight [a, b] + explicitWeight [a, c] + explicitWeight [b, c] +
      explicitWeight [a, b, c] := by
  simp [indexSubsetSum, List.sublists_cons, explicitWeight_empty,
    add_comm, add_left_comm, add_assoc]

/-- The genuine three-dimensional sign statement, including boundary coordinates.
    Its hypotheses contain only actual rough coagulation membership. -/
theorem indexSubsetSum_three_nonpos {a b c : ℝ} (hU : WeightH [a, b, c]) :
    indexSubsetSum [a, b, c] ≤ 0 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
  push_neg at hsmall
  have hla : 1 / 8 < a := hsmall a (by simp)
  have hlb : 1 / 8 < b := hsmall b (by simp)
  have hlc : 1 / 8 < c := hsmall c (by simp)
  have hsum : a + b + c = 1 := by
    simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hZA : WeightZ [a] := weightZ_sublist hZ (by simp)
  have hZB : WeightZ [b] := weightZ_sublist hZ (by simp)
  have hZC : WeightZ [c] := weightZ_sublist hZ (by simp)
  have hA := low_or_high_of_weightZ hZA
  have hB := low_or_high_of_weightZ hZB
  have hC := low_or_high_of_weightZ hZC
  simp only [WeightLow, WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hA hB hC
  have hgA := explicitWeight_singleton hZA (hU.2.1 a (by simp))
  have hgB := explicitWeight_singleton hZB (hU.2.1 b (by simp))
  have hgC := explicitWeight_singleton hZC (hU.2.1 c (by simp))
  have hgFull := explicitWeight_zero_of_sum_one (coagulationRegion_sum hU.1)
  have hgAB := explicitWeight_pair_le_one hla hlb
  have hgAC := explicitWeight_pair_le_one hla hlc
  have hgBC := explicitWeight_pair_le_one hlb hlc
  have hzAB : c < weightTheta → explicitWeight [a, b] = 0 := by
    intro hc
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hc
    linarith
  have hzAC : b < weightTheta → explicitWeight [a, c] = 0 := by
    intro hb
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hb
    linarith
  have hzBC : a < weightTheta → explicitWeight [b, c] = 0 := by
    intro ha
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at ha
    linarith
  rw [indexSubsetSum_three_expand, hgA, hgB, hgC, hgFull]
  by_cases ha : a < weightTheta <;> by_cases hb : b < weightTheta <;>
    by_cases hc : c < weightTheta
  all_goals simp only [ha, hb, hc, if_true, if_false]
  all_goals simp_all [weightTheta] <;> linarith

end GoldbachChowla
