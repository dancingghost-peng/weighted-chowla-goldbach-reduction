import GoldbachChowla.Weight.SignHigherCommon

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace GoldbachChowla

def weightPairEnvelope (a b : ℝ) : ℝ :=
  if a < (4 : ℝ)⁻¹ then (if b < (4 : ℝ)⁻¹ then 2 / 5 else 1)
  else if b < (4 : ℝ)⁻¹ then 1 else 0

theorem explicitWeight_pair_le_two_fifths {a b : ℝ}
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b)
    (hqa : a < (4 : ℝ)⁻¹) (hqb : b < (4 : ℝ)⁻¹) :
    explicitWeight [a, b] ≤ 2 / 5 := by
  classical
  unfold explicitWeight
  split
  · rw [weightRaw_pair_of_large ha hb]
    simp [weightBase, hqa, hqb]
  · norm_num

theorem explicitWeight_pair_le_envelope {a b : ℝ}
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b) :
    explicitWeight [a, b] ≤ weightPairEnvelope a b := by
  unfold weightPairEnvelope
  by_cases hqa : a < (4 : ℝ)⁻¹ <;> by_cases hqb : b < (4 : ℝ)⁻¹
  · rw [if_pos hqa, if_pos hqb]
    exact explicitWeight_pair_le_two_fifths ha hb hqa hqb
  · rw [if_pos hqa, if_neg hqb]
    exact explicitWeight_pair_le_one ha hb
  · rw [if_neg hqa, if_pos hqb]
    exact explicitWeight_pair_le_one ha hb
  · rw [if_neg hqa, if_neg hqb]
    have hz : explicitWeight [a, b] = 0 := by
      apply explicitWeight_zero_of_not_low
      have hqa' := le_of_not_gt hqa
      have hqb' := le_of_not_gt hqb
      unfold WeightLow weightTheta
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linarith
    rw [hz]

def weightPairSumFive (a b c d e : ℝ) : ℝ :=
  explicitWeight [a, b] +
  explicitWeight [a, c] +
  explicitWeight [a, d] +
  explicitWeight [a, e] +
  explicitWeight [b, c] +
  explicitWeight [b, d] +
  explicitWeight [b, e] +
  explicitWeight [c, d] +
  explicitWeight [c, e] +
  explicitWeight [d, e]

def weightTripleSumFive (a b c d e : ℝ) : ℝ :=
  explicitWeight [a, b, c] +
  explicitWeight [a, b, d] +
  explicitWeight [a, b, e] +
  explicitWeight [a, c, d] +
  explicitWeight [a, c, e] +
  explicitWeight [a, d, e] +
  explicitWeight [b, c, d] +
  explicitWeight [b, c, e] +
  explicitWeight [b, d, e] +
  explicitWeight [c, d, e]

theorem weightPairSumFive_le (a b c d e : ℝ)
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b) (hc : (1 / 8 : ℝ) < c) (hd : (1 / 8 : ℝ) < d) (he : (1 / 8 : ℝ) < e) :
    weightPairSumFive a b c d e ≤ 36 / 5 := by
  have hp_ab := explicitWeight_pair_le_envelope ha hb
  have hp_ac := explicitWeight_pair_le_envelope ha hc
  have hp_ad := explicitWeight_pair_le_envelope ha hd
  have hp_ae := explicitWeight_pair_le_envelope ha he
  have hp_bc := explicitWeight_pair_le_envelope hb hc
  have hp_bd := explicitWeight_pair_le_envelope hb hd
  have hp_be := explicitWeight_pair_le_envelope hb he
  have hp_cd := explicitWeight_pair_le_envelope hc hd
  have hp_ce := explicitWeight_pair_le_envelope hc he
  have hp_de := explicitWeight_pair_le_envelope hd he
  unfold weightPairSumFive
  unfold weightPairEnvelope at hp_ab hp_ac hp_ad hp_ae hp_bc hp_bd hp_be hp_cd hp_ce hp_de
  by_cases hqa : a < (4 : ℝ)⁻¹ <;> by_cases hqb : b < (4 : ℝ)⁻¹ <;> by_cases hqc : c < (4 : ℝ)⁻¹ <;> by_cases hqd : d < (4 : ℝ)⁻¹ <;> by_cases hqe : e < (4 : ℝ)⁻¹
  all_goals simp only [hqa, hqb, hqc, hqd, hqe, if_true, if_false] at hp_ab hp_ac hp_ad hp_ae hp_bc hp_bd hp_be hp_cd hp_ce hp_de
  all_goals linarith only [hp_ab, hp_ac, hp_ad, hp_ae, hp_bc, hp_bd, hp_be, hp_cd, hp_ce, hp_de]

theorem weightPairSumFive_le_four (a b c d e : ℝ)
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b) (hc : (1 / 8 : ℝ) < c) (hd : (1 / 8 : ℝ) < d) (he : (1 / 8 : ℝ) < e)
    (hqa : a < (4 : ℝ)⁻¹) (hqb : b < (4 : ℝ)⁻¹) (hqc : c < (4 : ℝ)⁻¹) (hqd : d < (4 : ℝ)⁻¹) (hqe : e < (4 : ℝ)⁻¹) :
    weightPairSumFive a b c d e ≤ 4 := by
  have hp_ab := explicitWeight_pair_le_two_fifths ha hb hqa hqb
  have hp_ac := explicitWeight_pair_le_two_fifths ha hc hqa hqc
  have hp_ad := explicitWeight_pair_le_two_fifths ha hd hqa hqd
  have hp_ae := explicitWeight_pair_le_two_fifths ha he hqa hqe
  have hp_bc := explicitWeight_pair_le_two_fifths hb hc hqb hqc
  have hp_bd := explicitWeight_pair_le_two_fifths hb hd hqb hqd
  have hp_be := explicitWeight_pair_le_two_fifths hb he hqb hqe
  have hp_cd := explicitWeight_pair_le_two_fifths hc hd hqc hqd
  have hp_ce := explicitWeight_pair_le_two_fifths hc he hqc hqe
  have hp_de := explicitWeight_pair_le_two_fifths hd he hqd hqe
  unfold weightPairSumFive
  linarith only [hp_ab, hp_ac, hp_ad, hp_ae, hp_bc, hp_bd, hp_be, hp_cd, hp_ce, hp_de]

theorem weightTripleSumFive_nonpos (a b c d e : ℝ)
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b) (hc : (1 / 8 : ℝ) < c) (hd : (1 / 8 : ℝ) < d) (he : (1 / 8 : ℝ) < e) :
    weightTripleSumFive a b c d e ≤ 0 := by
  have ht_abc := explicitWeight_triple_nonpos ha hb hc
  have ht_abd := explicitWeight_triple_nonpos ha hb hd
  have ht_abe := explicitWeight_triple_nonpos ha hb he
  have ht_acd := explicitWeight_triple_nonpos ha hc hd
  have ht_ace := explicitWeight_triple_nonpos ha hc he
  have ht_ade := explicitWeight_triple_nonpos ha hd he
  have ht_bcd := explicitWeight_triple_nonpos hb hc hd
  have ht_bce := explicitWeight_triple_nonpos hb hc he
  have ht_bde := explicitWeight_triple_nonpos hb hd he
  have ht_cde := explicitWeight_triple_nonpos hc hd he
  unfold weightTripleSumFive
  linarith only [ht_abc, ht_abd, ht_abe, ht_acd, ht_ace, ht_ade, ht_bcd, ht_bce, ht_bde, ht_cde]

theorem indexSubsetSum_five_expand (a b c d e : ℝ)
    (hlarge : ∀ u ∈ [a, b, c, d, e], (1 / 8 : ℝ) < u) :
    indexSubsetSum [a, b, c, d, e] =
      1 + explicitWeight [a] + explicitWeight [b] + explicitWeight [c] + explicitWeight [d] + explicitWeight [e] +
      weightPairSumFive a b c d e + weightTripleSumFive a b c d e := by
  rw [indexSubsetSum_eq_degree_three hlarge]
  simp [List.sublists_cons, List.filter_cons, explicitWeight_empty,
    weightPairSumFive, weightTripleSumFive] <;> ring

theorem indexSubsetSum_five_reduced {a b c d e : ℝ}
    (hU : WeightH [a, b, c, d, e])
    (hlarge : ∀ u ∈ [a, b, c, d, e], (1 / 8 : ℝ) < u) :
    indexSubsetSum [a, b, c, d, e] =
      -4 + weightPairSumFive a b c d e + weightTripleSumFive a b c d e := by
  have hZ := weightZ_of_coagulation hU.1
  have hg_a : explicitWeight [a] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a].Sublist [a, b, c, d, e] from List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))))
      (weightNu_le_of_large (hlarge a (by simp))),
      if_pos (by simpa [WeightLow] using hlo)]
  have hg_b : explicitWeight [b] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b].Sublist [a, b, c, d, e] from List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))))
      (weightNu_le_of_large (hlarge b (by simp))),
      if_pos (by simpa [WeightLow] using hlo)]
  have hg_c : explicitWeight [c] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c].Sublist [a, b, c, d, e] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))))
      (weightNu_le_of_large (hlarge c (by simp))),
      if_pos (by simpa [WeightLow] using hlo)]
  have hg_d : explicitWeight [d] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d].Sublist [a, b, c, d, e] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil)))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil)))))))
      (weightNu_le_of_large (hlarge d (by simp))),
      if_pos (by simpa [WeightLow] using hlo)]
  have hg_e : explicitWeight [e] = -1 := by
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [e].Sublist [a, b, c, d, e] from List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil)))))) (by simp)
    rw [explicitWeight_singleton (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil)))))))
      (weightNu_le_of_large (hlarge e (by simp))),
      if_pos (by simpa [WeightLow] using hlo)]
  rw [indexSubsetSum_five_expand a b c d e hlarge, hg_a, hg_b, hg_c, hg_d, hg_e]
  ring

theorem weightTripleSumFive_le_neg_of_big_head {a b c d e : ℝ}
    (hU : WeightH [a, b, c, d, e])
    (hlarge : ∀ u ∈ [a, b, c, d, e], (1 / 8 : ℝ) < u)
    (hbig : ¬a < (4 : ℝ)⁻¹) : weightTripleSumFive a b c d e ≤ -16 / 5 := by
  have hsum : a + b + c + d + e = 1 := by
    simpa [add_assoc] using coagulationRegion_sum hU.1
  have hZ := weightZ_of_coagulation hU.1
  have ha : (1 / 8 : ℝ) < a := hlarge a (by simp)
  have hb : (1 / 8 : ℝ) < b := hlarge b (by simp)
  have hc : (1 / 8 : ℝ) < c := hlarge c (by simp)
  have hd : (1 / 8 : ℝ) < d := hlarge d (by simp)
  have he : (1 / 8 : ℝ) < e := hlarge e (by simp)
  have ht_abc := explicitWeight_triple_nonpos ha hb hc
  have ht_abd := explicitWeight_triple_nonpos ha hb hd
  have ht_abe := explicitWeight_triple_nonpos ha hb he
  have ht_acd := explicitWeight_triple_nonpos ha hc hd
  have ht_ace := explicitWeight_triple_nonpos ha hc he
  have ht_ade := explicitWeight_triple_nonpos ha hd he
  have ht_bcd := explicitWeight_triple_nonpos hb hc hd
  have ht_bce := explicitWeight_triple_nonpos hb hc he
  have ht_bde := explicitWeight_triple_nonpos hb hd he
  have ht_cde := explicitWeight_triple_nonpos hc hd he
  by_contra hnot
  have hbad : -16 / 5 < weightTripleSumFive a b c d e := lt_of_not_ge hnot
  have hl_ab : a + b < weightTheta := by
    by_contra hpair
    have hband := low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))))
    have hhi := hband.resolve_left (by simpa [WeightLow] using hpair)
    have hlow : c + d + e < weightTheta := by
      unfold WeightHigh at hhi
      simp only [List.sum_cons, List.sum_nil, add_zero] at hhi
      unfold weightTheta
      linarith
    have hneg := explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.slnil)))))))
      (weightNu_le_of_large hc) (weightNu_le_of_large hd) (weightNu_le_of_large he)
      hc hd he hlow
    unfold weightTripleSumFive at hbad
    linarith only [hbad, hneg, ht_abc, ht_abd, ht_abe, ht_acd, ht_ace, ht_ade, ht_bcd, ht_bce, ht_bde, ht_cde]
  have hl_ac : a + c < weightTheta := by
    by_contra hpair
    have hband := low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil)))))))
    have hhi := hband.resolve_left (by simpa [WeightLow] using hpair)
    have hlow : b + d + e < weightTheta := by
      unfold WeightHigh at hhi
      simp only [List.sum_cons, List.sum_nil, add_zero] at hhi
      unfold weightTheta
      linarith
    have hneg := explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.slnil)))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hd) (weightNu_le_of_large he)
      hb hd he hlow
    unfold weightTripleSumFive at hbad
    linarith only [hbad, hneg, ht_abc, ht_abd, ht_abe, ht_acd, ht_ace, ht_ade, ht_bcd, ht_bce, ht_bde, ht_cde]
  have hl_ad : a + d < weightTheta := by
    by_contra hpair
    have hband := low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil)))))))
    have hhi := hband.resolve_left (by simpa [WeightLow] using hpair)
    have hlow : b + c + e < weightTheta := by
      unfold WeightHigh at hhi
      simp only [List.sum_cons, List.sum_nil, add_zero] at hhi
      unfold weightTheta
      linarith
    have hneg := explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil)))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hc) (weightNu_le_of_large he)
      hb hc he hlow
    unfold weightTripleSumFive at hbad
    linarith only [hbad, hneg, ht_abc, ht_abd, ht_abe, ht_acd, ht_ace, ht_ade, ht_bcd, ht_bce, ht_bde, ht_cde]
  have hl_ae : a + e < weightTheta := by
    by_contra hpair
    have hband := low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil)))))))
    have hhi := hband.resolve_left (by simpa [WeightLow] using hpair)
    have hlow : b + c + d < weightTheta := by
      unfold WeightHigh at hhi
      simp only [List.sum_cons, List.sum_nil, add_zero] at hhi
      unfold weightTheta
      linarith
    have hneg := explicitWeight_triple_eq_neg (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil)))))))
      (weightNu_le_of_large hb) (weightNu_le_of_large hc) (weightNu_le_of_large hd)
      hb hc hd hlow
    unfold weightTripleSumFive at hbad
    linarith only [hbad, hneg, ht_abc, ht_abd, ht_abe, ht_acd, ht_ace, ht_ade, ht_bcd, ht_bce, ht_bde, ht_cde]
  have hbig' := le_of_not_gt hbig
  unfold weightTheta at hl_ab hl_ac hl_ad hl_ae
  linarith only [hbig', hsum, hl_ab, hl_ac, hl_ad, hl_ae]

theorem indexSubsetSum_five_nonpos_of_big_head {a b c d e : ℝ}
    (hU : WeightH [a, b, c, d, e])
    (hlarge : ∀ u ∈ [a, b, c, d, e], (1 / 8 : ℝ) < u)
    (hbig : ¬a < (4 : ℝ)⁻¹) : indexSubsetSum [a, b, c, d, e] ≤ 0 := by
  have ha : (1 / 8 : ℝ) < a := hlarge a (by simp)
  have hb : (1 / 8 : ℝ) < b := hlarge b (by simp)
  have hc : (1 / 8 : ℝ) < c := hlarge c (by simp)
  have hd : (1 / 8 : ℝ) < d := hlarge d (by simp)
  have he : (1 / 8 : ℝ) < e := hlarge e (by simp)
  have hR := indexSubsetSum_five_reduced hU hlarge
  have hP := weightPairSumFive_le a b c d e ha hb hc hd he
  have hT := weightTripleSumFive_le_neg_of_big_head hU hlarge hbig
  linarith only [hR, hP, hT]

theorem weightH_perm {U V : List ℝ} (hp : U.Perm V) (hU : WeightH U) : WeightH V :=
  ⟨coagulationRegion_perm hp hU.1,
    (fun u hu => hU.2.1 u (hp.mem_iff.mpr hu)),
    by simpa only [← hp.length_eq] using hU.2.2⟩

theorem indexSubsetSum_five_nonpos {a b c d e : ℝ} (hU : WeightH [a, b, c, d, e]) :
    indexSubsetSum [a, b, c, d, e] ≤ 0 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c, d, e], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
  push_neg at hsmall
  have hlarge : ∀ u ∈ [a, b, c, d, e], (1 / 8 : ℝ) < u := hsmall
  have ha : (1 / 8 : ℝ) < a := hlarge a (by simp)
  have hb : (1 / 8 : ℝ) < b := hlarge b (by simp)
  have hc : (1 / 8 : ℝ) < c := hlarge c (by simp)
  have hd : (1 / 8 : ℝ) < d := hlarge d (by simp)
  have he : (1 / 8 : ℝ) < e := hlarge e (by simp)
  by_cases hqa : a < (4 : ℝ)⁻¹
  swap
  · exact indexSubsetSum_five_nonpos_of_big_head hU hlarge hqa
  by_cases hqb : b < (4 : ℝ)⁻¹
  swap
  · have hp : [a, b, c, d, e].Perm [b, a, c, d, e] := by
      simpa using (List.perm_middle : ([a] ++ b :: [c, d, e]).Perm
        (b :: ([a] ++ [c, d, e])))
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_five_nonpos_of_big_head (weightH_perm hp hU)
      (fun u hu => hlarge u (hp.mem_iff.mpr hu)) hqb
  by_cases hqc : c < (4 : ℝ)⁻¹
  swap
  · have hp : [a, b, c, d, e].Perm [c, a, b, d, e] := by
      simpa using (List.perm_middle : ([a, b] ++ c :: [d, e]).Perm
        (c :: ([a, b] ++ [d, e])))
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_five_nonpos_of_big_head (weightH_perm hp hU)
      (fun u hu => hlarge u (hp.mem_iff.mpr hu)) hqc
  by_cases hqd : d < (4 : ℝ)⁻¹
  swap
  · have hp : [a, b, c, d, e].Perm [d, a, b, c, e] := by
      simpa using (List.perm_middle : ([a, b, c] ++ d :: [e]).Perm
        (d :: ([a, b, c] ++ [e])))
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_five_nonpos_of_big_head (weightH_perm hp hU)
      (fun u hu => hlarge u (hp.mem_iff.mpr hu)) hqd
  by_cases hqe : e < (4 : ℝ)⁻¹
  swap
  · have hp : [a, b, c, d, e].Perm [e, a, b, c, d] := by
      simpa using (List.perm_middle : ([a, b, c, d] ++ e :: []).Perm
        (e :: ([a, b, c, d] ++ [])))
    rw [indexSubsetSum_perm hp]
    exact indexSubsetSum_five_nonpos_of_big_head (weightH_perm hp hU)
      (fun u hu => hlarge u (hp.mem_iff.mpr hu)) hqe
  have hR := indexSubsetSum_five_reduced hU hlarge
  have hP := weightPairSumFive_le_four a b c d e ha hb hc hd he hqa hqb hqc hqd hqe
  have hT := weightTripleSumFive_nonpos a b c d e ha hb hc hd he
  linarith only [hR, hP, hT]

end GoldbachChowla

