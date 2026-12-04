import GoldbachChowla.Weight.SignThree

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem weightRaw_triple_of_large {a b c : ℝ}
    (ha : 1 / 8 < a) (hb : 1 / 8 < b) (hc : 1 / 8 < c) :
    weightRaw [a, b, c] = -16 / 5 := by
  have ha' : (8 : ℝ)⁻¹ < a := by simpa only [one_div] using ha
  have hb' : (8 : ℝ)⁻¹ < b := by simpa only [one_div] using hb
  have hc' : (8 : ℝ)⁻¹ < c := by simpa only [one_div] using hc
  simp [weightRaw, weightSmallCoordinates, weightLargeCoordinates, weightBase,
    List.filter_cons, ha', hb', hc', not_le.mpr ha', not_le.mpr hb', not_le.mpr hc']

theorem explicitWeight_triple_nonpos {a b c : ℝ}
    (ha : 1 / 8 < a) (hb : 1 / 8 < b) (hc : 1 / 8 < c) :
    explicitWeight [a, b, c] ≤ 0 := by
  classical
  unfold explicitWeight
  split
  · rw [weightRaw_triple_of_large ha hb hc]
    norm_num
  · exact le_rfl

theorem explicitWeight_triple_eq_neg {a b c : ℝ}
    (hZ : WeightZ [a, b, c])
    (hna : weightNu ≤ a) (hnb : weightNu ≤ b) (hnc : weightNu ≤ c)
    (ha : 1 / 8 < a) (hb : 1 / 8 < b) (hc : 1 / 8 < c)
    (hlow : a + b + c < weightTheta) : explicitWeight [a, b, c] = -16 / 5 := by
  classical
  have hG : WeightG1 [a, b, c] := by
    refine ⟨hZ, ?_, ?_⟩
    · simpa using And.intro hna (And.intro hnb hnc)
    · simpa [WeightLow, add_assoc] using hlow
  rw [explicitWeight, if_pos hG, weightRaw_triple_of_large ha hb hc]

theorem explicitWeight_complement_pairs_le_one {a b c d : ℝ}
    (ha : 1 / 8 < a) (hb : 1 / 8 < b)
    (hc : 1 / 8 < c) (hd : 1 / 8 < d)
    (hsum : a + b + c + d = 1) :
    explicitWeight [a, b] + explicitWeight [c, d] ≤ 1 := by
  by_cases hl : a + b < weightTheta
  · have hz : explicitWeight [c, d] = 0 := by
      apply explicitWeight_zero_of_not_low
      unfold WeightLow weightTheta
      simp only [List.sum_cons, List.sum_nil, add_zero]
      unfold weightTheta at hl
      linarith
    rw [hz, add_zero]
    exact explicitWeight_pair_le_one ha hb
  · have hz : explicitWeight [a, b] = 0 := by
      apply explicitWeight_zero_of_not_low
      simpa [WeightLow] using hl
    rw [hz, zero_add]
    exact explicitWeight_pair_le_one hc hd

theorem indexSubsetSum_four_expand (a b c d : ℝ) :
    indexSubsetSum [a, b, c, d] =
      1 + explicitWeight [a] + explicitWeight [b] + explicitWeight [c] + explicitWeight [d] +
      explicitWeight [a, b] + explicitWeight [a, c] + explicitWeight [a, d] +
      explicitWeight [b, c] + explicitWeight [b, d] + explicitWeight [c, d] +
      explicitWeight [a, b, c] + explicitWeight [a, b, d] +
      explicitWeight [a, c, d] + explicitWeight [b, c, d] + explicitWeight [a, b, c, d] := by
  simp [indexSubsetSum, List.sublists_cons, explicitWeight_empty,
    add_comm, add_left_comm, add_assoc]

theorem indexSubsetSum_four_nonpos {a b c d : ℝ} (hU : WeightH [a, b, c, d]) :
    indexSubsetSum [a, b, c, d] ≤ 0 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c, d], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
  push_neg at hsmall
  have hla : 1 / 8 < a := hsmall a (by simp)
  have hlb : 1 / 8 < b := hsmall b (by simp)
  have hlc : 1 / 8 < c := hsmall c (by simp)
  have hld : 1 / 8 < d := hsmall d (by simp)
  have hsum : a + b + c + d = 1 := by
    simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hZA : WeightZ [a] := weightZ_sublist hZ (by simp)
  have hZB : WeightZ [b] := weightZ_sublist hZ (by simp)
  have hZC : WeightZ [c] := weightZ_sublist hZ (by simp)
  have hZD : WeightZ [d] := weightZ_sublist hZ (by simp)
  have hnA := hU.2.1 a (by simp)
  have hnB := hU.2.1 b (by simp)
  have hnC := hU.2.1 c (by simp)
  have hnD := hU.2.1 d (by simp)
  have hgA := explicitWeight_singleton hZA hnA
  have hgB := explicitWeight_singleton hZB hnB
  have hgC := explicitWeight_singleton hZC hnC
  have hgD := explicitWeight_singleton hZD hnD
  have hgFull := explicitWeight_zero_of_sum_one (coagulationRegion_sum hU.1)
  have hp1 := explicitWeight_complement_pairs_le_one hla hlb hlc hld hsum
  have hp2 := explicitWeight_complement_pairs_le_one hla hlc hlb hld
    (show a + c + b + d = 1 by linarith)
  have hp3 := explicitWeight_complement_pairs_le_one hla hld hlb hlc
    (show a + d + b + c = 1 by linarith)
  have htABC := explicitWeight_triple_nonpos hla hlb hlc
  have htABD := explicitWeight_triple_nonpos hla hlb hld
  have htACD := explicitWeight_triple_nonpos hla hlc hld
  have htBCD := explicitWeight_triple_nonpos hlb hlc hld
  have hnA' : ¬a < weightTheta → explicitWeight [b, c, d] = -16 / 5 := by
    intro hnot
    have hhigh := (low_or_high_of_weightZ hZA).resolve_left
      (by simpa [WeightLow] using hnot)
    apply explicitWeight_triple_eq_neg (weightZ_sublist hZ (by simp))
      hnB hnC hnD hlb hlc hld
    unfold WeightHigh at hhigh
    simp only [List.sum_singleton] at hhigh
    unfold weightTheta
    linarith
  have hnB' : ¬b < weightTheta → explicitWeight [a, c, d] = -16 / 5 := by
    intro hnot
    have hhigh := (low_or_high_of_weightZ hZB).resolve_left
      (by simpa [WeightLow] using hnot)
    apply explicitWeight_triple_eq_neg (weightZ_sublist hZ (by simp))
      hnA hnC hnD hla hlc hld
    unfold WeightHigh at hhigh
    simp only [List.sum_singleton] at hhigh
    unfold weightTheta
    linarith
  have hnC' : ¬c < weightTheta → explicitWeight [a, b, d] = -16 / 5 := by
    intro hnot
    have hhigh := (low_or_high_of_weightZ hZC).resolve_left
      (by simpa [WeightLow] using hnot)
    apply explicitWeight_triple_eq_neg (weightZ_sublist hZ (by simp))
      hnA hnB hnD hla hlb hld
    unfold WeightHigh at hhigh
    simp only [List.sum_singleton] at hhigh
    unfold weightTheta
    linarith
  have hnD' : ¬d < weightTheta → explicitWeight [a, b, c] = -16 / 5 := by
    intro hnot
    have hhigh := (low_or_high_of_weightZ hZD).resolve_left
      (by simpa [WeightLow] using hnot)
    apply explicitWeight_triple_eq_neg (weightZ_sublist hZ (by simp))
      hnA hnB hnC hla hlb hlc
    unfold WeightHigh at hhigh
    simp only [List.sum_singleton] at hhigh
    unfold weightTheta
    linarith
  have hsA : (if a < weightTheta then (-1 : ℝ) else 0) +
      explicitWeight [b, c, d] ≤ -1 := by
    by_cases ha : a < weightTheta
    · rw [if_pos ha]
      linarith
    · rw [if_neg ha, hnA' ha]
      norm_num
  have hsB : (if b < weightTheta then (-1 : ℝ) else 0) +
      explicitWeight [a, c, d] ≤ -1 := by
    by_cases hb : b < weightTheta
    · rw [if_pos hb]
      linarith
    · rw [if_neg hb, hnB' hb]
      norm_num
  have hsC : (if c < weightTheta then (-1 : ℝ) else 0) +
      explicitWeight [a, b, d] ≤ -1 := by
    by_cases hc : c < weightTheta
    · rw [if_pos hc]
      linarith
    · rw [if_neg hc, hnC' hc]
      norm_num
  have hsD : (if d < weightTheta then (-1 : ℝ) else 0) +
      explicitWeight [a, b, c] ≤ -1 := by
    by_cases hd : d < weightTheta
    · rw [if_pos hd]
      linarith
    · rw [if_neg hd, hnD' hd]
      norm_num
  rw [indexSubsetSum_four_expand, hgA, hgB, hgC, hgD, hgFull]
  linarith

end GoldbachChowla
