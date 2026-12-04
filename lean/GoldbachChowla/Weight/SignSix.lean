import GoldbachChowla.Weight.SignHigherCommon

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace GoldbachChowla

theorem indexSubsetSum_six_expand (a b c d e f : ℝ)
    (hlarge : ∀ u ∈ [a, b, c, d, e, f], (1 / 8 : ℝ) < u) :
    indexSubsetSum [a, b, c, d, e, f] =
      1 + explicitWeight [a] +
      explicitWeight [b] +
      explicitWeight [c] +
      explicitWeight [d] +
      explicitWeight [e] +
      explicitWeight [f] +
      explicitWeight [a, b] +
      explicitWeight [a, c] +
      explicitWeight [a, d] +
      explicitWeight [a, e] +
      explicitWeight [a, f] +
      explicitWeight [b, c] +
      explicitWeight [b, d] +
      explicitWeight [b, e] +
      explicitWeight [b, f] +
      explicitWeight [c, d] +
      explicitWeight [c, e] +
      explicitWeight [c, f] +
      explicitWeight [d, e] +
      explicitWeight [d, f] +
      explicitWeight [e, f] +
      explicitWeight [a, b, c] +
      explicitWeight [a, b, d] +
      explicitWeight [a, b, e] +
      explicitWeight [a, b, f] +
      explicitWeight [a, c, d] +
      explicitWeight [a, c, e] +
      explicitWeight [a, c, f] +
      explicitWeight [a, d, e] +
      explicitWeight [a, d, f] +
      explicitWeight [a, e, f] +
      explicitWeight [b, c, d] +
      explicitWeight [b, c, e] +
      explicitWeight [b, c, f] +
      explicitWeight [b, d, e] +
      explicitWeight [b, d, f] +
      explicitWeight [b, e, f] +
      explicitWeight [c, d, e] +
      explicitWeight [c, d, f] +
      explicitWeight [c, e, f] +
      explicitWeight [d, e, f] := by
  rw [indexSubsetSum_eq_degree_three hlarge]
  simp [List.sublists_cons, List.filter_cons, explicitWeight_empty] <;> ring

theorem indexSubsetSum_six_nonpos {a b c d e f : ℝ}
    (hU : WeightH [a, b, c, d, e, f]) : indexSubsetSum [a, b, c, d, e, f] ≤ 0 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c, d, e, f], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
  push_neg at hsmall
  have hlarge : ∀ u ∈ [a, b, c, d, e, f], (1 / 8 : ℝ) < u := hsmall
  have ha : (1 / 8 : ℝ) < a := hlarge a (by simp)
  have hb : (1 / 8 : ℝ) < b := hlarge b (by simp)
  have hc : (1 / 8 : ℝ) < c := hlarge c (by simp)
  have hd : (1 / 8 : ℝ) < d := hlarge d (by simp)
  have he : (1 / 8 : ℝ) < e := hlarge e (by simp)
  have hf : (1 / 8 : ℝ) < f := hlarge f (by simp)
  have hsum : a + b + c + d + e + f = 1 := by
    simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have hg_a : explicitWeight [a] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a].Sublist [a, b, c, d, e, f] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightNu_le_of_large ha), if_pos (by simpa [WeightLow] using hlo)]
  have hg_b : explicitWeight [b] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b].Sublist [a, b, c, d, e, f] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightNu_le_of_large hb), if_pos (by simpa [WeightLow] using hlo)]
  have hg_c : explicitWeight [c] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c].Sublist [a, b, c, d, e, f] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightNu_le_of_large hc), if_pos (by simpa [WeightLow] using hlo)]
  have hg_d : explicitWeight [d] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d].Sublist [a, b, c, d, e, f] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightNu_le_of_large hd), if_pos (by simpa [WeightLow] using hlo)]
  have hg_e : explicitWeight [e] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [e].Sublist [a, b, c, d, e, f] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightNu_le_of_large he), if_pos (by simpa [WeightLow] using hlo)]
  have hg_f : explicitWeight [f] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [f].Sublist [a, b, c, d, e, f] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      (weightNu_le_of_large hf), if_pos (by simpa [WeightLow] using hlo)]
  have hp_ab : explicitWeight [a, b] ≤ 1 := explicitWeight_pair_le_one ha hb
  have hp_ac : explicitWeight [a, c] ≤ 1 := explicitWeight_pair_le_one ha hc
  have hp_ad : explicitWeight [a, d] ≤ 1 := explicitWeight_pair_le_one ha hd
  have hp_ae : explicitWeight [a, e] ≤ 1 := explicitWeight_pair_le_one ha he
  have hp_af : explicitWeight [a, f] ≤ 1 := explicitWeight_pair_le_one ha hf
  have hp_bc : explicitWeight [b, c] ≤ 1 := explicitWeight_pair_le_one hb hc
  have hp_bd : explicitWeight [b, d] ≤ 1 := explicitWeight_pair_le_one hb hd
  have hp_be : explicitWeight [b, e] ≤ 1 := explicitWeight_pair_le_one hb he
  have hp_bf : explicitWeight [b, f] ≤ 1 := explicitWeight_pair_le_one hb hf
  have hp_cd : explicitWeight [c, d] ≤ 1 := explicitWeight_pair_le_one hc hd
  have hp_ce : explicitWeight [c, e] ≤ 1 := explicitWeight_pair_le_one hc he
  have hp_cf : explicitWeight [c, f] ≤ 1 := explicitWeight_pair_le_one hc hf
  have hp_de : explicitWeight [d, e] ≤ 1 := explicitWeight_pair_le_one hd he
  have hp_df : explicitWeight [d, f] ≤ 1 := explicitWeight_pair_le_one hd hf
  have hp_ef : explicitWeight [e, f] ≤ 1 := explicitWeight_pair_le_one he hf
  have ht_abc : explicitWeight [a, b, c] + explicitWeight [d, e, f] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      ha hb hc hd he hf
      (show a + b + c + d + e + f = 1 by linarith)
  have ht_abd : explicitWeight [a, b, d] + explicitWeight [c, e, f] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      ha hb hd hc he hf
      (show a + b + d + c + e + f = 1 by linarith)
  have ht_abe : explicitWeight [a, b, e] + explicitWeight [c, d, f] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      ha hb he hc hd hf
      (show a + b + e + c + d + f = 1 by linarith)
  have ht_abf : explicitWeight [a, b, f] + explicitWeight [c, d, e] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))))
      ha hb hf hc hd he
      (show a + b + f + c + d + e = 1 by linarith)
  have ht_acd : explicitWeight [a, c, d] + explicitWeight [b, e, f] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      ha hc hd hb he hf
      (show a + c + d + b + e + f = 1 by linarith)
  have ht_ace : explicitWeight [a, c, e] + explicitWeight [b, d, f] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      ha hc he hb hd hf
      (show a + c + e + b + d + f = 1 by linarith)
  have ht_acf : explicitWeight [a, c, f] + explicitWeight [b, d, e] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))))
      ha hc hf hb hd he
      (show a + c + f + b + d + e = 1 by linarith)
  have ht_ade : explicitWeight [a, d, e] + explicitWeight [b, c, f] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      ha hd he hb hc hf
      (show a + d + e + b + c + f = 1 by linarith)
  have ht_adf : explicitWeight [a, d, f] + explicitWeight [b, c, e] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil))))))))
      ha hd hf hb hc he
      (show a + d + f + b + c + e = 1 by linarith)
  have ht_aef : explicitWeight [a, e, f] + explicitWeight [b, c, d] = -16 / 5 :=
    explicitWeight_complement_triples_eq_neg
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.slnil))))))))
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil))))))))
      ha he hf hb hc hd
      (show a + e + f + b + c + d = 1 by linarith)
  rw [indexSubsetSum_six_expand a b c d e f hlarge, hg_a, hg_b, hg_c, hg_d, hg_e, hg_f]
  linarith only [hp_ab, hp_ac, hp_ad, hp_ae, hp_af, hp_bc, hp_bd, hp_be, hp_bf, hp_cd, hp_ce, hp_cf, hp_de, hp_df, hp_ef, ht_abc, ht_abd, ht_abe, ht_abf, ht_acd, ht_ace, ht_acf, ht_ade, ht_adf, ht_aef]

end GoldbachChowla

