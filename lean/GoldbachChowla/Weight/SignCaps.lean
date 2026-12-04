import GoldbachChowla.Weight.FullSign

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace GoldbachChowla

theorem weightBase_pair_ge_two_fifths (a b : ℝ) : (2 / 5 : ℝ) ≤ weightBase [a, b] := by
  classical
  simp only [weightBase, List.length_cons, List.length_nil]
  norm_num
  split_ifs <;> norm_num

theorem explicitWeight_pair_nonneg {a b : ℝ}
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b) :
    0 ≤ explicitWeight [a, b] := by
  classical
  unfold explicitWeight
  split
  · rw [weightRaw_pair_of_large ha hb]
    linarith [weightBase_pair_ge_two_fifths a b]
  · exact le_rfl

theorem explicitWeight_pair_ge_two_fifths_of_low {a b : ℝ}
    (hZ : WeightZ [a, b]) (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b)
    (hlo : a + b < weightTheta) : (2 / 5 : ℝ) ≤ explicitWeight [a, b] := by
  classical
  have hG : WeightG1 [a, b] :=
    ⟨hZ, by simpa using And.intro (weightNu_le_of_large ha) (weightNu_le_of_large hb),
      by simpa [WeightLow] using hlo⟩
  rw [explicitWeight, if_pos hG, weightRaw_pair_of_large ha hb]
  exact weightBase_pair_ge_two_fifths a b

theorem explicitWeight_pair_eq_two_fifths_of_low_small_quarter {a b : ℝ}
    (hZ : WeightZ [a, b]) (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b)
    (hlo : a + b < weightTheta) (hqa : a < 1 / 4) (hqb : b < 1 / 4) :
    explicitWeight [a, b] = 2 / 5 := by
  classical
  have hG : WeightG1 [a, b] :=
    ⟨hZ, by simpa using And.intro (weightNu_le_of_large ha) (weightNu_le_of_large hb),
      by simpa [WeightLow] using hlo⟩
  have hqa' : a < (4 : ℝ)⁻¹ := by simpa only [one_div] using hqa
  have hqb' : b < (4 : ℝ)⁻¹ := by simpa only [one_div] using hqb
  rw [explicitWeight, if_pos hG, weightRaw_pair_of_large ha hb]
  simp [weightBase, hqa', hqb']

theorem explicitWeight_zero_of_high_member {U : List ℝ} {z : ℝ}
    (hpos : ∀ u ∈ U, 0 ≤ u) (hzmem : z ∈ U) (hz : (9 / 16 : ℝ) < z) :
    explicitWeight U = 0 := by
  have hs : [z].Sublist U := List.singleton_sublist.mpr hzmem
  have hle : z ≤ U.sum := by simpa using hs.sum_le_sum hpos
  apply explicitWeight_zero_of_not_low
  unfold WeightLow weightTheta
  linarith

theorem explicitWeight_singleton_ge_neg_one {z : ℝ}
    (hZ : WeightZ [z]) (hnu : weightNu ≤ z) : (-1 : ℝ) ≤ explicitWeight [z] := by
  rw [explicitWeight_singleton hZ hnu]
  split_ifs <;> norm_num

theorem indexSubsetSum_three_loss_le_two {a b c : ℝ} (hU : WeightH [a, b, c]) :
    -indexSubsetSum [a, b, c] ≤ 2 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
  push_neg at hsmall
  have ha : (1 / 8 : ℝ) < a := hsmall a (by simp)
  have hb : (1 / 8 : ℝ) < b := hsmall b (by simp)
  have hc : (1 / 8 : ℝ) < c := hsmall c (by simp)
  have hZ := weightZ_of_coagulation hU.1
  have hsA := explicitWeight_singleton_ge_neg_one
    (weightZ_sublist hZ (by simp)) (weightNu_le_of_large ha)
  have hsB := explicitWeight_singleton_ge_neg_one
    (weightZ_sublist hZ (by simp)) (weightNu_le_of_large hb)
  have hsC := explicitWeight_singleton_ge_neg_one
    (weightZ_sublist hZ (by simp)) (weightNu_le_of_large hc)
  have hpAB := explicitWeight_pair_nonneg ha hb
  have hpAC := explicitWeight_pair_nonneg ha hc
  have hpBC := explicitWeight_pair_nonneg hb hc
  have hfull := explicitWeight_zero_of_sum_one (coagulationRegion_sum hU.1)
  rw [indexSubsetSum_three_expand, hfull]
  linarith only [hsA, hsB, hsC, hpAB, hpAC, hpBC]

theorem indexSubsetSum_three_loss_le_three_fifths_of_high_last {a b c : ℝ}
    (hU : WeightH [a, b, c]) (hhigh : (9 / 16 : ℝ) < c) :
    -indexSubsetSum [a, b, c] ≤ 3 / 5 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
  push_neg at hsmall
  have ha : (1 / 8 : ℝ) < a := hsmall a (by simp)
  have hb : (1 / 8 : ℝ) < b := hsmall b (by simp)
  have hc : (1 / 8 : ℝ) < c := hsmall c (by simp)
  have hsum : a + b + c = 1 := by simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hla : a < weightTheta := by unfold weightTheta; linarith
  have hlb : b < weightTheta := by unfold weightTheta; linarith
  have hlo : a + b < weightTheta := by unfold weightTheta; linarith
  have hgA : explicitWeight [a] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (by simp))
      (weightNu_le_of_large ha), if_pos hla]
  have hgB : explicitWeight [b] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (by simp))
      (weightNu_le_of_large hb), if_pos hlb]
  have hz : ∀ V : List ℝ, V.Sublist [a, b, c] → c ∈ V → explicitWeight V = 0 := by
    intro V hs hm
    apply explicitWeight_zero_of_high_member (fun v hv => ?_) hm hhigh
    exact le_of_lt (lt_trans (by norm_num) (hsmall v (hs.subset hv)))
  have hgC := hz [c] (by simp) (by simp)
  have hgAC := hz [a, c] (by simp) (by simp)
  have hgBC := hz [b, c] (by simp) (by simp)
  have hpAB := explicitWeight_pair_ge_two_fifths_of_low
    (weightZ_sublist hZ (by simp)) ha hb hlo
  have hfull := explicitWeight_zero_of_sum_one (coagulationRegion_sum hU.1)
  rw [indexSubsetSum_three_expand, hgA, hgB, hgC, hgAC, hgBC, hfull]
  linarith only [hpAB]

theorem explicitWeight_complement_pairs_ge_two_fifths {a b c d : ℝ}
    (hZ1 : WeightZ [a, b]) (hZ2 : WeightZ [c, d])
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b)
    (hc : (1 / 8 : ℝ) < c) (hd : (1 / 8 : ℝ) < d)
    (hsum : a + b + c + d = 1) :
    (2 / 5 : ℝ) ≤ explicitWeight [a, b] + explicitWeight [c, d] := by
  rcases low_or_high_of_weightZ hZ1 with hl | hh
  · have hl' : a + b < weightTheta := by simpa [WeightLow] using hl
    have hg := explicitWeight_pair_ge_two_fifths_of_low hZ1 ha hb hl'
    have hz : explicitWeight [c, d] = 0 := by
      apply explicitWeight_zero_of_not_low
      unfold WeightLow weightTheta
      simp only [List.sum_cons, List.sum_nil, add_zero]
      unfold weightTheta at hl'
      linarith
    rw [hz, add_zero]
    exact hg
  · have hh' : (9 / 16 : ℝ) < a + b := by simpa [WeightHigh] using hh
    have hz : explicitWeight [a, b] = 0 := by
      apply explicitWeight_zero_of_not_low
      unfold WeightLow weightTheta
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linarith
    have hl : c + d < weightTheta := by unfold weightTheta; linarith
    have hg := explicitWeight_pair_ge_two_fifths_of_low hZ2 hc hd hl
    rw [hz, zero_add]
    exact hg

theorem indexSubsetSum_four_loss_le_nine_fifths_of_all_low {a b c d : ℝ}
    (hU : WeightH [a, b, c, d]) (hlow : ∀ u ∈ [a, b, c, d], u < weightTheta) :
    -indexSubsetSum [a, b, c, d] ≤ 9 / 5 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c, d], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
  push_neg at hsmall
  have ha : (1 / 8 : ℝ) < a := hsmall a (by simp)
  have hb : (1 / 8 : ℝ) < b := hsmall b (by simp)
  have hc : (1 / 8 : ℝ) < c := hsmall c (by simp)
  have hd : (1 / 8 : ℝ) < d := hsmall d (by simp)
  have hsum : a + b + c + d = 1 := by simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hgA : explicitWeight [a] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (by simp))
      (weightNu_le_of_large ha), if_pos (hlow a (by simp))]
  have hgB : explicitWeight [b] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (by simp))
      (weightNu_le_of_large hb), if_pos (hlow b (by simp))]
  have hgC : explicitWeight [c] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (by simp))
      (weightNu_le_of_large hc), if_pos (hlow c (by simp))]
  have hgD : explicitWeight [d] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (by simp))
      (weightNu_le_of_large hd), if_pos (hlow d (by simp))]
  have hABC : explicitWeight [a, b, c] = 0 := by
    apply explicitWeight_zero_of_not_low
    have hh := hlow d (by simp)
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hh
    linarith
  have hABD : explicitWeight [a, b, d] = 0 := by
    apply explicitWeight_zero_of_not_low
    have hh := hlow c (by simp)
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hh
    linarith
  have hACD : explicitWeight [a, c, d] = 0 := by
    apply explicitWeight_zero_of_not_low
    have hh := hlow b (by simp)
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hh
    linarith
  have hBCD : explicitWeight [b, c, d] = 0 := by
    apply explicitWeight_zero_of_not_low
    have hh := hlow a (by simp)
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hh
    linarith
  have hp1 := explicitWeight_complement_pairs_ge_two_fifths
    (weightZ_sublist hZ (by simp)) (weightZ_sublist hZ (by simp)) ha hb hc hd hsum
  have hp2 := explicitWeight_complement_pairs_ge_two_fifths
    (weightZ_sublist hZ (by simp)) (weightZ_sublist hZ (by simp)) ha hc hb hd
    (show a + c + b + d = 1 by linarith)
  have hp3 := explicitWeight_complement_pairs_ge_two_fifths
    (weightZ_sublist hZ (by simp)) (weightZ_sublist hZ (by simp)) ha hd hb hc
    (show a + d + b + c = 1 by linarith)
  have hfull := explicitWeight_zero_of_sum_one (coagulationRegion_sum hU.1)
  rw [indexSubsetSum_four_expand, hgA, hgB, hgC, hgD, hABC, hABD, hACD, hBCD, hfull]
  linarith only [hp1, hp2, hp3]

end GoldbachChowla
