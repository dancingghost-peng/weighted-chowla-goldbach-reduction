import GoldbachChowla.Weight.SignCaps

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace GoldbachChowla

theorem indexSubsetSum_three_loss_le_three_fifths_of_high_coordinate {a b c : ℝ}
    (hU : WeightH [a, b, c]) (hhigh : ∃ z ∈ [a, b, c], (9 / 16 : ℝ) < z) :
    -indexSubsetSum [a, b, c] ≤ 3 / 5 := by
  rcases hhigh with ⟨z, hz, hzh⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · have hp : [z, b, c].Perm [b, c, z] := by
      simpa using (List.perm_append_comm : ([z] ++ [b, c]).Perm ([b, c] ++ [z]))
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_three_loss_le_three_fifths_of_high_last (weightH_perm hp hU) hzh
  · have hp : [a, z, c].Perm [a, c, z] := (List.Perm.swap c z []).cons a
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_three_loss_le_three_fifths_of_high_last (weightH_perm hp hU) hzh
  · exact indexSubsetSum_three_loss_le_three_fifths_of_high_last hU hzh

theorem indexSubsetSum_four_eq_neg_four_of_high_last {a b c d : ℝ}
    (hU : WeightH [a, b, c, d])
    (hlarge : ∀ u ∈ [a, b, c, d], (1 / 8 : ℝ) < u)
    (hhigh : (9 / 16 : ℝ) < d) : indexSubsetSum [a, b, c, d] = -4 := by
  have ha : (1 / 8 : ℝ) < a := hlarge a (by simp)
  have hb : (1 / 8 : ℝ) < b := hlarge b (by simp)
  have hc : (1 / 8 : ℝ) < c := hlarge c (by simp)
  have hd : (1 / 8 : ℝ) < d := hlarge d (by simp)
  have hsum : a + b + c + d = 1 := by simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hlowABC : a + b + c < weightTheta := by unfold weightTheta; linarith
  have hla : a < weightTheta := by unfold weightTheta; linarith
  have hqa : a < 1 / 4 := by linarith
  have hgA : explicitWeight [a] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.slnil))))))
      (weightNu_le_of_large ha), if_pos hla]
  have hlb : b < weightTheta := by unfold weightTheta; linarith
  have hqb : b < 1 / 4 := by linarith
  have hgB : explicitWeight [b] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.slnil))))))
      (weightNu_le_of_large hb), if_pos hlb]
  have hlc : c < weightTheta := by unfold weightTheta; linarith
  have hqc : c < 1 / 4 := by linarith
  have hgC : explicitWeight [c] = -1 := by
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.slnil))))))
      (weightNu_le_of_large hc), if_pos hlc]
  have hgAB : explicitWeight [a, b] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.slnil)))))) ha hb _ hqa hqb
    unfold weightTheta at hlowABC ⊢
    linarith
  have hgAC : explicitWeight [a, c] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.slnil)))))) ha hc _ hqa hqc
    unfold weightTheta at hlowABC ⊢
    linarith
  have hgBC : explicitWeight [b, c] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.slnil)))))) hb hc _ hqb hqc
    unfold weightTheta at hlowABC ⊢
    linarith
  have hgABC : explicitWeight [a, b, c] = -16 / 5 :=
    explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.slnil))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hb) (weightNu_le_of_large hc)
      ha hb hc hlowABC
  have hz : ∀ V : List ℝ, V.Sublist [a, b, c, d] → d ∈ V → explicitWeight V = 0 := by
    intro V hs hm
    apply explicitWeight_zero_of_high_member (fun v hv => ?_) hm hhigh
    exact le_of_lt (lt_trans (by norm_num) (hlarge v (hs.subset hv)))
  have hgD := hz [d] (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.slnil))))) (by simp)
  have hgAD := hz [a, d] (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.slnil))))) (by simp)
  have hgBD := hz [b, d] (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.slnil))))) (by simp)
  have hgCD := hz [c, d] (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.slnil))))) (by simp)
  have hgABD := hz [a, b, d] (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.slnil))))) (by simp)
  have hgACD := hz [a, c, d] (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.slnil))))) (by simp)
  have hgBCD := hz [b, c, d] (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.slnil))))) (by simp)
  have hfull := explicitWeight_zero_of_sum_one (coagulationRegion_sum hU.1)
  rw [indexSubsetSum_four_expand, hgA, hgB, hgC, hgD, hgAB, hgAC, hgAD,
    hgBC, hgBD, hgCD, hgABC, hgABD, hgACD, hgBCD, hfull]
  norm_num

theorem indexSubsetSum_four_loss_le_four_of_high_last {a b c d : ℝ}
    (hU : WeightH [a, b, c, d]) (hhigh : (9 / 16 : ℝ) < d) :
    -indexSubsetSum [a, b, c, d] ≤ 4 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c, d], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
  push_neg at hsmall
  rw [indexSubsetSum_four_eq_neg_four_of_high_last hU hsmall hhigh]
  norm_num

theorem indexSubsetSum_four_loss_le_four_of_high_coordinate {a b c d : ℝ}
    (hU : WeightH [a, b, c, d])
    (hhigh : ∃ z ∈ [a, b, c, d], (9 / 16 : ℝ) < z) :
    -indexSubsetSum [a, b, c, d] ≤ 4 := by
  rcases hhigh with ⟨z, hz, hzh⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · have hp : [z, b, c, d].Perm [b, c, d, z] := by
      simpa using (List.perm_append_comm : ([z] ++ [b, c, d]).Perm ([b, c, d] ++ [z]))
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_four_loss_le_four_of_high_last (weightH_perm hp hU) hzh
  · have hp : [a, z, c, d].Perm [a, c, d, z] := by
      simpa using (List.perm_append_comm : ([z] ++ [c, d]).Perm ([c, d] ++ [z])).cons a
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_four_loss_le_four_of_high_last (weightH_perm hp hU) hzh
  · have hp : [a, b, z, d].Perm [a, b, d, z] := ((List.Perm.swap d z []).cons b).cons a
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_four_loss_le_four_of_high_last (weightH_perm hp hU) hzh
  · exact indexSubsetSum_four_loss_le_four_of_high_last hU hzh

theorem indexSubsetSum_four_loss_le_four {a b c d : ℝ} (hU : WeightH [a, b, c, d]) :
    -indexSubsetSum [a, b, c, d] ≤ 4 := by
  classical
  by_cases hall : ∀ u ∈ [a, b, c, d], u < weightTheta
  · exact (indexSubsetSum_four_loss_le_nine_fifths_of_all_low hU hall).trans (by norm_num)
  push_neg at hall
  rcases hall with ⟨z, hz, hnot⟩
  have hZ := weightZ_of_coagulation hU.1
  have hzs : WeightZ [z] := weightZ_sublist hZ (List.singleton_sublist.mpr hz)
  rcases low_or_high_of_weightZ hzs with hlo | hhi
  · have hl : z < weightTheta := by simpa [WeightLow] using hlo
    exact False.elim (not_lt_of_ge hnot hl)
  · apply indexSubsetSum_four_loss_le_four_of_high_coordinate hU
    exact ⟨z, hz, by simpa [WeightHigh] using hhi⟩

end GoldbachChowla

