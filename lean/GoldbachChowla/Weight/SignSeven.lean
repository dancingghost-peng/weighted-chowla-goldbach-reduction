import GoldbachChowla.Weight.SignHigherCommon

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace GoldbachChowla

theorem indexSubsetSum_seven_expand (a b c d e f g : ℝ)
    (hlarge : ∀ u ∈ [a, b, c, d, e, f, g], (1 / 8 : ℝ) < u) :
    indexSubsetSum [a, b, c, d, e, f, g] =
      1 + explicitWeight [a] +
      explicitWeight [b] +
      explicitWeight [c] +
      explicitWeight [d] +
      explicitWeight [e] +
      explicitWeight [f] +
      explicitWeight [g] +
      explicitWeight [a, b] +
      explicitWeight [a, c] +
      explicitWeight [a, d] +
      explicitWeight [a, e] +
      explicitWeight [a, f] +
      explicitWeight [a, g] +
      explicitWeight [b, c] +
      explicitWeight [b, d] +
      explicitWeight [b, e] +
      explicitWeight [b, f] +
      explicitWeight [b, g] +
      explicitWeight [c, d] +
      explicitWeight [c, e] +
      explicitWeight [c, f] +
      explicitWeight [c, g] +
      explicitWeight [d, e] +
      explicitWeight [d, f] +
      explicitWeight [d, g] +
      explicitWeight [e, f] +
      explicitWeight [e, g] +
      explicitWeight [f, g] +
      explicitWeight [a, b, c] +
      explicitWeight [a, b, d] +
      explicitWeight [a, b, e] +
      explicitWeight [a, b, f] +
      explicitWeight [a, b, g] +
      explicitWeight [a, c, d] +
      explicitWeight [a, c, e] +
      explicitWeight [a, c, f] +
      explicitWeight [a, c, g] +
      explicitWeight [a, d, e] +
      explicitWeight [a, d, f] +
      explicitWeight [a, d, g] +
      explicitWeight [a, e, f] +
      explicitWeight [a, e, g] +
      explicitWeight [a, f, g] +
      explicitWeight [b, c, d] +
      explicitWeight [b, c, e] +
      explicitWeight [b, c, f] +
      explicitWeight [b, c, g] +
      explicitWeight [b, d, e] +
      explicitWeight [b, d, f] +
      explicitWeight [b, d, g] +
      explicitWeight [b, e, f] +
      explicitWeight [b, e, g] +
      explicitWeight [b, f, g] +
      explicitWeight [c, d, e] +
      explicitWeight [c, d, f] +
      explicitWeight [c, d, g] +
      explicitWeight [c, e, f] +
      explicitWeight [c, e, g] +
      explicitWeight [c, f, g] +
      explicitWeight [d, e, f] +
      explicitWeight [d, e, g] +
      explicitWeight [d, f, g] +
      explicitWeight [e, f, g] := by
  rw [indexSubsetSum_eq_degree_three hlarge]
  simp [List.sublists_cons, List.filter_cons, explicitWeight_empty] <;> ring

theorem indexSubsetSum_seven_nonpos {a b c d e f g : ℝ}
    (hU : WeightH [a, b, c, d, e, f, g]) : indexSubsetSum [a, b, c, d, e, f, g] ≤ 0 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c, d, e, f, g], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
  push_neg at hsmall
  have hlarge : ∀ u ∈ [a, b, c, d, e, f, g], (1 / 8 : ℝ) < u := hsmall
  have ha : (1 / 8 : ℝ) < a := hlarge a (by simp)
  have hb : (1 / 8 : ℝ) < b := hlarge b (by simp)
  have hc : (1 / 8 : ℝ) < c := hlarge c (by simp)
  have hd : (1 / 8 : ℝ) < d := hlarge d (by simp)
  have he : (1 / 8 : ℝ) < e := hlarge e (by simp)
  have hf : (1 / 8 : ℝ) < f := hlarge f (by simp)
  have hg : (1 / 8 : ℝ) < g := hlarge g (by simp)
  have hsum : a + b + c + d + e + f + g = 1 := by
    simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hg_a : explicitWeight [a] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha), if_pos (by simpa [WeightLow] using hlo)]
  have hg_b : explicitWeight [b] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb), if_pos (by simpa [WeightLow] using hlo)]
  have hg_c : explicitWeight [c] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hc), if_pos (by simpa [WeightLow] using hlo)]
  have hg_d : explicitWeight [d] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hd), if_pos (by simpa [WeightLow] using hlo)]
  have hg_e : explicitWeight [e] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [e].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large he), if_pos (by simpa [WeightLow] using hlo)]
  have hg_f : explicitWeight [f] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hf), if_pos (by simpa [WeightLow] using hlo)]
  have hg_g : explicitWeight [g] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hg), if_pos (by simpa [WeightLow] using hlo)]
  have hp_ab : explicitWeight [a, b] ≤ 1 := explicitWeight_pair_le_one ha hb
  have hp_ac : explicitWeight [a, c] ≤ 1 := explicitWeight_pair_le_one ha hc
  have hp_ad : explicitWeight [a, d] ≤ 1 := explicitWeight_pair_le_one ha hd
  have hp_ae : explicitWeight [a, e] ≤ 1 := explicitWeight_pair_le_one ha he
  have hp_af : explicitWeight [a, f] ≤ 1 := explicitWeight_pair_le_one ha hf
  have hp_ag : explicitWeight [a, g] ≤ 1 := explicitWeight_pair_le_one ha hg
  have hp_bc : explicitWeight [b, c] ≤ 1 := explicitWeight_pair_le_one hb hc
  have hp_bd : explicitWeight [b, d] ≤ 1 := explicitWeight_pair_le_one hb hd
  have hp_be : explicitWeight [b, e] ≤ 1 := explicitWeight_pair_le_one hb he
  have hp_bf : explicitWeight [b, f] ≤ 1 := explicitWeight_pair_le_one hb hf
  have hp_bg : explicitWeight [b, g] ≤ 1 := explicitWeight_pair_le_one hb hg
  have hp_cd : explicitWeight [c, d] ≤ 1 := explicitWeight_pair_le_one hc hd
  have hp_ce : explicitWeight [c, e] ≤ 1 := explicitWeight_pair_le_one hc he
  have hp_cf : explicitWeight [c, f] ≤ 1 := explicitWeight_pair_le_one hc hf
  have hp_cg : explicitWeight [c, g] ≤ 1 := explicitWeight_pair_le_one hc hg
  have hp_de : explicitWeight [d, e] ≤ 1 := explicitWeight_pair_le_one hd he
  have hp_df : explicitWeight [d, f] ≤ 1 := explicitWeight_pair_le_one hd hf
  have hp_dg : explicitWeight [d, g] ≤ 1 := explicitWeight_pair_le_one hd hg
  have hp_ef : explicitWeight [e, f] ≤ 1 := explicitWeight_pair_le_one he hf
  have hp_eg : explicitWeight [e, g] ≤ 1 := explicitWeight_pair_le_one he hg
  have hp_fg : explicitWeight [f, g] ≤ 1 := explicitWeight_pair_le_one hf hg
  have ht_abc : explicitWeight [a, b, c] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, b, c].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hb) (weightNu_le_of_large hc)
      ha hb hc (by simpa [WeightLow, add_assoc] using hlo)
  have ht_abd : explicitWeight [a, b, d] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, b, d].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hb) (weightNu_le_of_large hd)
      ha hb hd (by simpa [WeightLow, add_assoc] using hlo)
  have ht_abe : explicitWeight [a, b, e] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, b, e].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hb) (weightNu_le_of_large he)
      ha hb he (by simpa [WeightLow, add_assoc] using hlo)
  have ht_abf : explicitWeight [a, b, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, b, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hb) (weightNu_le_of_large hf)
      ha hb hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_abg : explicitWeight [a, b, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, b, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hb) (weightNu_le_of_large hg)
      ha hb hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_acd : explicitWeight [a, c, d] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, c, d].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hc) (weightNu_le_of_large hd)
      ha hc hd (by simpa [WeightLow, add_assoc] using hlo)
  have ht_ace : explicitWeight [a, c, e] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, c, e].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hc) (weightNu_le_of_large he)
      ha hc he (by simpa [WeightLow, add_assoc] using hlo)
  have ht_acf : explicitWeight [a, c, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, c, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hc) (weightNu_le_of_large hf)
      ha hc hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_acg : explicitWeight [a, c, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, c, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hc) (weightNu_le_of_large hg)
      ha hc hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_ade : explicitWeight [a, d, e] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, d, e].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hd) (weightNu_le_of_large he)
      ha hd he (by simpa [WeightLow, add_assoc] using hlo)
  have ht_adf : explicitWeight [a, d, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, d, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hd) (weightNu_le_of_large hf)
      ha hd hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_adg : explicitWeight [a, d, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, d, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hd) (weightNu_le_of_large hg)
      ha hd hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_aef : explicitWeight [a, e, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, e, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large he) (weightNu_le_of_large hf)
      ha he hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_aeg : explicitWeight [a, e, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, e, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large he) (weightNu_le_of_large hg)
      ha he hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_afg : explicitWeight [a, f, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, f, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large ha) (weightNu_le_of_large hf) (weightNu_le_of_large hg)
      ha hf hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bcd : explicitWeight [b, c, d] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, c, d].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hc) (weightNu_le_of_large hd)
      hb hc hd (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bce : explicitWeight [b, c, e] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, c, e].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hc) (weightNu_le_of_large he)
      hb hc he (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bcf : explicitWeight [b, c, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, c, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hc) (weightNu_le_of_large hf)
      hb hc hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bcg : explicitWeight [b, c, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, c, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hc) (weightNu_le_of_large hg)
      hb hc hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bde : explicitWeight [b, d, e] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, d, e].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hd) (weightNu_le_of_large he)
      hb hd he (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bdf : explicitWeight [b, d, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, d, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hd) (weightNu_le_of_large hf)
      hb hd hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bdg : explicitWeight [b, d, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, d, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hd) (weightNu_le_of_large hg)
      hb hd hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bef : explicitWeight [b, e, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, e, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large he) (weightNu_le_of_large hf)
      hb he hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_beg : explicitWeight [b, e, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, e, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large he) (weightNu_le_of_large hg)
      hb he hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_bfg : explicitWeight [b, f, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, f, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hf) (weightNu_le_of_large hg)
      hb hf hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_cde : explicitWeight [c, d, e] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, d, e].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hc) (weightNu_le_of_large hd) (weightNu_le_of_large he)
      hc hd he (by simpa [WeightLow, add_assoc] using hlo)
  have ht_cdf : explicitWeight [c, d, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, d, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hc) (weightNu_le_of_large hd) (weightNu_le_of_large hf)
      hc hd hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_cdg : explicitWeight [c, d, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, d, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hc) (weightNu_le_of_large hd) (weightNu_le_of_large hg)
      hc hd hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_cef : explicitWeight [c, e, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, e, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hc) (weightNu_le_of_large he) (weightNu_le_of_large hf)
      hc he hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_ceg : explicitWeight [c, e, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, e, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hc) (weightNu_le_of_large he) (weightNu_le_of_large hg)
      hc he hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_cfg : explicitWeight [c, f, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, f, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hc) (weightNu_le_of_large hf) (weightNu_le_of_large hg)
      hc hf hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_def : explicitWeight [d, e, f] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, e, f].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hd) (weightNu_le_of_large he) (weightNu_le_of_large hf)
      hd he hf (by simpa [WeightLow, add_assoc] using hlo)
  have ht_deg : explicitWeight [d, e, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, e, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hd) (weightNu_le_of_large he) (weightNu_le_of_large hg)
      hd he hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_dfg : explicitWeight [d, f, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, f, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large hd) (weightNu_le_of_large hf) (weightNu_le_of_large hg)
      hd hf hg (by simpa [WeightLow, add_assoc] using hlo)
  have ht_efg : explicitWeight [e, f, g] = -16 / 5 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [e, f, g].Sublist [a, b, c, d, e, f, g] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))) (by simp)
    exact explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil)))))))))
      (weightNu_le_of_large he) (weightNu_le_of_large hf) (weightNu_le_of_large hg)
      he hf hg (by simpa [WeightLow, add_assoc] using hlo)
  rw [indexSubsetSum_seven_expand a b c d e f g hlarge, hg_a, hg_b, hg_c, hg_d, hg_e, hg_f, hg_g, ht_abc, ht_abd, ht_abe, ht_abf, ht_abg, ht_acd, ht_ace, ht_acf, ht_acg, ht_ade, ht_adf, ht_adg, ht_aef, ht_aeg, ht_afg, ht_bcd, ht_bce, ht_bcf, ht_bcg, ht_bde, ht_bdf, ht_bdg, ht_bef, ht_beg, ht_bfg, ht_cde, ht_cdf, ht_cdg, ht_cef, ht_ceg, ht_cfg, ht_def, ht_deg, ht_dfg, ht_efg]
  linarith only [hp_ab, hp_ac, hp_ad, hp_ae, hp_af, hp_ag, hp_bc, hp_bd, hp_be, hp_bf, hp_bg, hp_cd, hp_ce, hp_cf, hp_cg, hp_de, hp_df, hp_dg, hp_ef, hp_eg, hp_fg]

end GoldbachChowla

