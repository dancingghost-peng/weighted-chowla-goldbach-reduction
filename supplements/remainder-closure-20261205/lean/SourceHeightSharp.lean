import GoldbachChowla.Weight.SignCapsFour
import GoldbachChowla.Source.NormalizationBridge
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.deprecated false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace GoldbachChowla

theorem indexSubsetSum_five_loss_le_36 {a b c d e : ℝ}
    (hU : WeightH [a, b, c, d, e]) :
    -indexSubsetSum [a, b, c, d, e] ≤ 36 := by
  by_cases hsmall : ∃ z ∈ [a, b, c, d, e], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
  push_neg at hsmall
  have hlarge : ∀ u ∈ [a, b, c, d, e], (1 / 8 : ℝ) < u := hsmall
  have hR := indexSubsetSum_five_reduced hU hlarge
  have ha : (1 / 8 : ℝ) < a := hlarge a (by simp)
  have hb : (1 / 8 : ℝ) < b := hlarge b (by simp)
  have hc : (1 / 8 : ℝ) < c := hlarge c (by simp)
  have hd : (1 / 8 : ℝ) < d := hlarge d (by simp)
  have he : (1 / 8 : ℝ) < e := hlarge e (by simp)
  have hp_ab := explicitWeight_pair_nonneg ha hb
  have hp_ac := explicitWeight_pair_nonneg ha hc
  have hp_ad := explicitWeight_pair_nonneg ha hd
  have hp_ae := explicitWeight_pair_nonneg ha he
  have hp_bc := explicitWeight_pair_nonneg hb hc
  have hp_bd := explicitWeight_pair_nonneg hb hd
  have hp_be := explicitWeight_pair_nonneg hb he
  have hp_cd := explicitWeight_pair_nonneg hc hd
  have hp_ce := explicitWeight_pair_nonneg hc he
  have hp_de := explicitWeight_pair_nonneg hd he
  have ht_abc : (-(16 / 5) : ℝ) ≤ explicitWeight [a, b, c] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_abd : (-(16 / 5) : ℝ) ≤ explicitWeight [a, b, d] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_abe : (-(16 / 5) : ℝ) ≤ explicitWeight [a, b, e] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_acd : (-(16 / 5) : ℝ) ≤ explicitWeight [a, c, d] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_ace : (-(16 / 5) : ℝ) ≤ explicitWeight [a, c, e] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_ade : (-(16 / 5) : ℝ) ≤ explicitWeight [a, d, e] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_bcd : (-(16 / 5) : ℝ) ≤ explicitWeight [b, c, d] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_bce : (-(16 / 5) : ℝ) ≤ explicitWeight [b, c, e] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_bde : (-(16 / 5) : ℝ) ≤ explicitWeight [b, d, e] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_cde : (-(16 / 5) : ℝ) ≤ explicitWeight [c, d, e] := (abs_le.mp (abs_explicitWeight_le _)).1
  unfold weightPairSumFive weightTripleSumFive at hR
  linarith only [hR, hp_ab, hp_ac, hp_ad, hp_ae, hp_bc, hp_bd, hp_be, hp_cd, hp_ce, hp_de, ht_abc, ht_abd, ht_abe, ht_acd, ht_ace, ht_ade, ht_bcd, ht_bce, ht_bde, ht_cde]

theorem indexSubsetSum_six_loss_le_31 {a b c d e f : ℝ}
    (hU : WeightH [a, b, c, d, e, f]) : -indexSubsetSum [a, b, c, d, e, f] ≤ 31 := by
  classical
  by_cases hsmall : ∃ z ∈ [a, b, c, d, e, f], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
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
  have hp_ab : (2 / 5 : ℝ) ≤ explicitWeight [a, b] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) ha hb
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, b].Sublist [a, b, c, d, e, f] from (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ac : (2 / 5 : ℝ) ≤ explicitWeight [a, c] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) ha hc
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, c].Sublist [a, b, c, d, e, f] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ad : (2 / 5 : ℝ) ≤ explicitWeight [a, d] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) ha hd
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, d].Sublist [a, b, c, d, e, f] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ae : (2 / 5 : ℝ) ≤ explicitWeight [a, e] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) ha he
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, e].Sublist [a, b, c, d, e, f] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_af : (2 / 5 : ℝ) ≤ explicitWeight [a, f] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) ha hf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, f].Sublist [a, b, c, d, e, f] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_bc : (2 / 5 : ℝ) ≤ explicitWeight [b, c] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) hb hc
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, c].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_bd : (2 / 5 : ℝ) ≤ explicitWeight [b, d] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) hb hd
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, d].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_be : (2 / 5 : ℝ) ≤ explicitWeight [b, e] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) hb he
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, e].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_bf : (2 / 5 : ℝ) ≤ explicitWeight [b, f] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) hb hf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, f].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_cd : (2 / 5 : ℝ) ≤ explicitWeight [c, d] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) hc hd
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, d].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ce : (2 / 5 : ℝ) ≤ explicitWeight [c, e] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) hc he
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, e].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_cf : (2 / 5 : ℝ) ≤ explicitWeight [c, f] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) hc hf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, f].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_de : (2 / 5 : ℝ) ≤ explicitWeight [d, e] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) hd he
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, e].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_df : (2 / 5 : ℝ) ≤ explicitWeight [d, f] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) hd hf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, f].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ef : (2 / 5 : ℝ) ≤ explicitWeight [e, f] := by
    apply explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) he hf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [e, f].Sublist [a, b, c, d, e, f] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.slnil)))))))) (by simp)
    simpa [WeightLow] using hlo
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


theorem indexSubsetSum_seven_eq_neg_548_fifths_of_large {a b c d e f g : ℝ}
    (hU : WeightH [a, b, c, d, e, f, g])
    (hlarge : ∀ u ∈ [a, b, c, d, e, f, g], (1 / 8 : ℝ) < u) :
    indexSubsetSum [a, b, c, d, e, f, g] = -548 / 5 := by
  classical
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
  have hqa : a < (1 / 4 : ℝ) := by linarith only [hsum, hb, hc, hd, he, hf, hg]
  have hqb : b < (1 / 4 : ℝ) := by linarith only [hsum, ha, hc, hd, he, hf, hg]
  have hqc : c < (1 / 4 : ℝ) := by linarith only [hsum, ha, hb, hd, he, hf, hg]
  have hqd : d < (1 / 4 : ℝ) := by linarith only [hsum, ha, hb, hc, he, hf, hg]
  have hqe : e < (1 / 4 : ℝ) := by linarith only [hsum, ha, hb, hc, hd, hf, hg]
  have hqf : f < (1 / 4 : ℝ) := by linarith only [hsum, ha, hb, hc, hd, he, hg]
  have hqg : g < (1 / 4 : ℝ) := by linarith only [hsum, ha, hb, hc, hd, he, hf]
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
  have hp_ab : explicitWeight [a, b] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) ha hb _ hqa hqb
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, b].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ac : explicitWeight [a, c] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) ha hc _ hqa hqc
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, c].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ad : explicitWeight [a, d] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) ha hd _ hqa hqd
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, d].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ae : explicitWeight [a, e] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) ha he _ hqa hqe
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, e].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_af : explicitWeight [a, f] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) ha hf _ hqa hqf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, f].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ag : explicitWeight [a, g] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) ha hg _ hqa hqg
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [a, g].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons₂ a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_bc : explicitWeight [b, c] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) hb hc _ hqb hqc
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, c].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_bd : explicitWeight [b, d] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) hb hd _ hqb hqd
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, d].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_be : explicitWeight [b, e] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) hb he _ hqb hqe
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, e].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_bf : explicitWeight [b, f] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) hb hf _ hqb hqf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, f].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_bg : explicitWeight [b, g] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) hb hg _ hqb hqg
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [b, g].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_cd : explicitWeight [c, d] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) hc hd _ hqc hqd
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, d].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ce : explicitWeight [c, e] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) hc he _ hqc hqe
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, e].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_cf : explicitWeight [c, f] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) hc hf _ hqc hqf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, f].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_cg : explicitWeight [c, g] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) hc hg _ hqc hqg
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [c, g].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_de : explicitWeight [d, e] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) hd he _ hqd hqe
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, e].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_df : explicitWeight [d, f] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) hd hf _ hqd hqf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, f].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_dg : explicitWeight [d, g] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) hd hg _ hqd hqg
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [d, g].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_ef : explicitWeight [e, f] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) he hf _ hqe hqf
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [e, f].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons₂ f (List.Sublist.cons g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_eg : explicitWeight [e, g] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) he hg _ hqe hqg
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [e, g].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.cons f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
  have hp_fg : explicitWeight [f, g] = 2 / 5 := by
    apply explicitWeight_pair_eq_two_fifths_of_low_small_quarter
      (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) hf hg _ hqf hqg
    have hlo := weightLow_of_complement_length_ge_four hU.1 hlarge
      (show [f, g].Sublist [a, b, c, d, e, f, g] from (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.cons₂ f (List.Sublist.cons₂ g (List.Sublist.slnil))))))))) (by simp)
    simpa [WeightLow] using hlo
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


theorem indexSubsetSum_seven_loss_le_548_fifths {a b c d e f g : ℝ}
    (hU : WeightH [a, b, c, d, e, f, g]) :
    -indexSubsetSum [a, b, c, d, e, f, g] ≤ 548 / 5 := by
  by_cases hsmall : ∃ z ∈ [a, b, c, d, e, f, g], z ≤ (1 / 8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
  push_neg at hsmall
  rw [indexSubsetSum_seven_eq_neg_548_fifths_of_large hU hsmall]
  norm_num

theorem indexSubsetSum_loss_le_548_fifths {U : List ℝ} (hU : WeightH U) :
    -indexSubsetSum U ≤ 548 / 5 := by
  by_cases hlen : 8 ≤ U.length
  · rw [indexSubsetSum_eq_zero_of_length_ge_eight hU hlen]
    norm_num
  rcases U with _ | ⟨a, U⟩
  · simp [WeightH] at hU
  rcases U with _ | ⟨b, U⟩
  · simp [WeightH] at hU
  rcases U with _ | ⟨c, U⟩
  · rw [indexSubsetSum_two_eq_zero hU]
    norm_num
  rcases U with _ | ⟨d, U⟩
  · exact (indexSubsetSum_three_loss_le_two hU).trans (by norm_num)
  rcases U with _ | ⟨e, U⟩
  · exact (indexSubsetSum_four_loss_le_four hU).trans (by norm_num)
  rcases U with _ | ⟨f, U⟩
  · exact (indexSubsetSum_five_loss_le_36 hU).trans (by norm_num)
  rcases U with _ | ⟨g, U⟩
  · exact (indexSubsetSum_six_loss_le_31 hU).trans (by norm_num)
  rcases U with _ | ⟨h, U⟩
  · exact indexSubsetSum_seven_loss_le_548_fifths hU
  simp only [List.length_cons] at hlen
  omega

theorem abs_indexSubsetSum_le_548_fifths {U : List ℝ} (hU : WeightH U) :
    |indexSubsetSum U| ≤ 548 / 5 := by
  rw [abs_of_nonpos (weight_sign hU)]
  exact indexSubsetSum_loss_le_548_fifths hU

def sharpSourceHeight : ℝ := 548 / 5

theorem sharpSourceHeight_nonneg : 0 ≤ sharpSourceHeight := by
  norm_num [sharpSourceHeight]

theorem actualSource_integerWeight_abs_le_sharp (s : Shell) (N n : ℕ)
    (hF : actualSource s N n ≠ 0) : |integerWeight n| ≤ sharpSourceHeight := by
  have hE := (actualSource_support s N n hF).2.2
  by_cases hp : n.Prime
  · rw [integerWeight_prime hp]
    norm_num [sharpSourceHeight]
  · have hn := actualSource_nonzero_gt_one s N n hF
    have hrough := actualSource_nonzero_rough s N n hF
    have hsq := actualSource_nonzero_squarefree s N n hF
    have hcoag := (sourceRegion_not_prime s N n hE hp).1.2.2
    rw [integerWeight_eq_indexSubsetSum_of_rough_squarefree n hn hrough hsq]
    exact abs_indexSubsetSum_le_548_fifths
      (logVector_weightH_of_rough_composite n hn hrough hcoag hp)

theorem actualSource_abs_le_sharp (s : Shell) (N n : ℕ) :
    |actualSource s N n| ≤ Real.log n * sharpSourceHeight := by
  by_cases hF : actualSource s N n = 0
  · rw [hF, abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg n) sharpSourceHeight_nonneg
  · unfold actualSource
    split
    · rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact mul_le_mul_of_nonneg_left
        (actualSource_integerWeight_abs_le_sharp s N n hF) (Real.log_natCast_nonneg n)
    · simpa using mul_nonneg (Real.log_natCast_nonneg n) sharpSourceHeight_nonneg

theorem actualSource_abs_le_sharp_log_target (s : Shell) (N n : ℕ)
    (hn : n ∈ Finset.Ico 1 N) :
    |actualSource s N n| ≤ Real.log N * sharpSourceHeight := by
  obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hn
  have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hnlt.le)
  exact (actualSource_abs_le_sharp s N n).trans
    (mul_le_mul_of_nonneg_right hlog sharpSourceHeight_nonneg)

#print axioms indexSubsetSum_seven_eq_neg_548_fifths_of_large
#print axioms abs_indexSubsetSum_le_548_fifths
#print axioms actualSource_abs_le_sharp_log_target
end GoldbachChowla
