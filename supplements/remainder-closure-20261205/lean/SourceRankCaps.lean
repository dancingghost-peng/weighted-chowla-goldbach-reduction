import SourceHeightSharp
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.deprecated false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Classical
namespace GoldbachChowla

theorem indexSubsetSum_five_loss_le_72_fifths_of_max_head {a b c d e : ℝ}
    (hU : WeightH [a,b,c,d,e]) (hmax : ∀ x ∈ [a,b,c,d,e], x ≤ a) :
    -indexSubsetSum [a,b,c,d,e] ≤ 72/5 := by
  by_cases hsmall : ∃ z ∈ [a,b,c,d,e], z ≤ (1/8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    norm_num
  push Not at hsmall
  have hlarge : ∀ u ∈ [a,b,c,d,e], (1/8 : ℝ) < u := hsmall
  have hZ := weightZ_of_coagulation hU.1
  have hsum : a+b+c+d+e=1 := by simpa [add_assoc] using coagulationRegion_sum hU.1
  have hR := indexSubsetSum_five_reduced hU hlarge
  have ha : (1/8 : ℝ) < a := hlarge a (by simp)
  have hma : a ≤ a := hmax a (by simp)
  have hb : (1/8 : ℝ) < b := hlarge b (by simp)
  have hmb : b ≤ a := hmax b (by simp)
  have hc : (1/8 : ℝ) < c := hlarge c (by simp)
  have hmc : c ≤ a := hmax c (by simp)
  have hd : (1/8 : ℝ) < d := hlarge d (by simp)
  have hmd : d ≤ a := hmax d (by simp)
  have he : (1/8 : ℝ) < e := hlarge e (by simp)
  have hme : e ≤ a := hmax e (by simp)
  have hl_bc : b+c < weightTheta := by
    rcases low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil))))))) with hl | hh
    · simpa [WeightLow] using hl
    · simp only [WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hh
      linarith only [hsum, hh, hmb, hmc, hd, he]
  have hp_bc : (2/5 : ℝ) ≤ explicitWeight [b,c] :=
    explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons e (List.Sublist.slnil))))))) hb hc hl_bc
  have hl_bd : b+d < weightTheta := by
    rcases low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil))))))) with hl | hh
    · simpa [WeightLow] using hl
    · simp only [WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hh
      linarith only [hsum, hh, hmb, hmd, hc, he]
  have hp_bd : (2/5 : ℝ) ≤ explicitWeight [b,d] :=
    explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil))))))) hb hd hl_bd
  have hl_be : b+e < weightTheta := by
    rcases low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil))))))) with hl | hh
    · simpa [WeightLow] using hl
    · simp only [WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hh
      linarith only [hsum, hh, hmb, hme, hc, hd]
  have hp_be : (2/5 : ℝ) ≤ explicitWeight [b,e] :=
    explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons₂ b (List.Sublist.cons c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil))))))) hb he hl_be
  have hl_cd : c+d < weightTheta := by
    rcases low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil))))))) with hl | hh
    · simpa [WeightLow] using hl
    · simp only [WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hh
      linarith only [hsum, hh, hmc, hmd, hb, he]
  have hp_cd : (2/5 : ℝ) ≤ explicitWeight [c,d] :=
    explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons₂ d (List.Sublist.cons e (List.Sublist.slnil))))))) hc hd hl_cd
  have hl_ce : c+e < weightTheta := by
    rcases low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil))))))) with hl | hh
    · simpa [WeightLow] using hl
    · simp only [WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hh
      linarith only [hsum, hh, hmc, hme, hb, hd]
  have hp_ce : (2/5 : ℝ) ≤ explicitWeight [c,e] :=
    explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons₂ c (List.Sublist.cons d (List.Sublist.cons₂ e (List.Sublist.slnil))))))) hc he hl_ce
  have hl_de : d+e < weightTheta := by
    rcases low_or_high_of_weightZ (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.slnil))))))) with hl | hh
    · simpa [WeightLow] using hl
    · simp only [WeightHigh, List.sum_cons, List.sum_nil, add_zero] at hh
      linarith only [hsum, hh, hmd, hme, hb, hc]
  have hp_de : (2/5 : ℝ) ≤ explicitWeight [d,e] :=
    explicitWeight_pair_ge_two_fifths_of_low (weightZ_sublist hZ (List.Sublist.cons a (List.Sublist.cons b (List.Sublist.cons c (List.Sublist.cons₂ d (List.Sublist.cons₂ e (List.Sublist.slnil))))))) hd he hl_de
  have hp_ab := explicitWeight_pair_nonneg ha hb
  have hp_ac := explicitWeight_pair_nonneg ha hc
  have hp_ad := explicitWeight_pair_nonneg ha hd
  have hp_ae := explicitWeight_pair_nonneg ha he
  have ht_abc : explicitWeight [a,b,c] = 0 := by
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hl_de
    linarith only [hsum, hl_de]
  have ht_abd : explicitWeight [a,b,d] = 0 := by
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hl_ce
    linarith only [hsum, hl_ce]
  have ht_abe : explicitWeight [a,b,e] = 0 := by
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hl_cd
    linarith only [hsum, hl_cd]
  have ht_acd : explicitWeight [a,c,d] = 0 := by
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hl_be
    linarith only [hsum, hl_be]
  have ht_ace : explicitWeight [a,c,e] = 0 := by
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hl_bd
    linarith only [hsum, hl_bd]
  have ht_ade : explicitWeight [a,d,e] = 0 := by
    apply explicitWeight_zero_of_not_low
    unfold WeightLow weightTheta
    simp only [List.sum_cons, List.sum_nil, add_zero]
    unfold weightTheta at hl_bc
    linarith only [hsum, hl_bc]
  have ht_bcd : (-(16/5) : ℝ) ≤ explicitWeight [b,c,d] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_bce : (-(16/5) : ℝ) ≤ explicitWeight [b,c,e] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_bde : (-(16/5) : ℝ) ≤ explicitWeight [b,d,e] := (abs_le.mp (abs_explicitWeight_le _)).1
  have ht_cde : (-(16/5) : ℝ) ≤ explicitWeight [c,d,e] := (abs_le.mp (abs_explicitWeight_le _)).1
  unfold weightPairSumFive weightTripleSumFive at hR
  linarith only [hR, hp_ab, hp_ac, hp_ad, hp_ae, hp_bc, hp_bd, hp_be, hp_cd, hp_ce, hp_de, ht_abc, ht_abd, ht_abe, ht_acd, ht_ace, ht_ade, ht_bcd, ht_bce, ht_bde, ht_cde]

theorem indexSubsetSum_five_loss_le_72_fifths {a b c d e : ℝ}
    (hU : WeightH [a,b,c,d,e]) : -indexSubsetSum [a,b,c,d,e] ≤ 72/5 := by
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image ({a,b,c,d,e} : Finset ℝ)
    (fun x : ℝ => x) (by simp)
  have hm' : ∀ x ∈ [a,b,c,d,e], x ≤ z := by
    intro x hx
    exact hm x (by simpa using hx)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with hz | hz | hz | hz | hz
  · subst z
    exact indexSubsetSum_five_loss_le_72_fifths_of_max_head hU hm'
  · subst z
    have hp : [a,b,c,d,e].Perm [b,a,c,d,e] := by
      simpa using (List.perm_middle : ([a] ++ b :: [c, d, e]).Perm
        (b :: ([a] ++ [c, d, e])))
    rw [indexSubsetSum_perm hp]
    apply indexSubsetSum_five_loss_le_72_fifths_of_max_head (weightH_perm hp hU)
    intro v hv
    exact hm' v (hp.mem_iff.mpr hv)
  · subst z
    have hp : [a,b,c,d,e].Perm [c,a,b,d,e] := by
      simpa using (List.perm_middle : ([a, b] ++ c :: [d, e]).Perm
        (c :: ([a, b] ++ [d, e])))
    rw [indexSubsetSum_perm hp]
    apply indexSubsetSum_five_loss_le_72_fifths_of_max_head (weightH_perm hp hU)
    intro v hv
    exact hm' v (hp.mem_iff.mpr hv)
  · subst z
    have hp : [a,b,c,d,e].Perm [d,a,b,c,e] := by
      simpa using (List.perm_middle : ([a, b, c] ++ d :: [e]).Perm
        (d :: ([a, b, c] ++ [e])))
    rw [indexSubsetSum_perm hp]
    apply indexSubsetSum_five_loss_le_72_fifths_of_max_head (weightH_perm hp hU)
    intro v hv
    exact hm' v (hp.mem_iff.mpr hv)
  · subst z
    have hp : [a,b,c,d,e].Perm [e,a,b,c,d] := by
      simpa using (List.perm_middle : ([a, b, c, d] ++ e :: []).Perm
        (e :: ([a, b, c, d] ++ [])))
    rw [indexSubsetSum_perm hp]
    apply indexSubsetSum_five_loss_le_72_fifths_of_max_head (weightH_perm hp hU)
    intro v hv
    exact hm' v (hp.mem_iff.mpr hv)

def sourceRankHeight (r : ℕ) : ℝ :=
  match r with
  | 1 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 72/5
  | 6 => 31
  | 7 => 548/5
  | _ => 0

theorem sourceRankHeight_nonneg (r : ℕ) : 0 ≤ sourceRankHeight r := by
  unfold sourceRankHeight
  split <;> norm_num

theorem indexSubsetSum_loss_le_rank_height {U : List ℝ} (hU : WeightH U) :
    -indexSubsetSum U ≤ sourceRankHeight U.length := by
  by_cases hlen : 8 ≤ U.length
  · rw [indexSubsetSum_eq_zero_of_length_ge_eight hU hlen]
    simpa only [neg_zero] using sourceRankHeight_nonneg U.length
  rcases U with _ | ⟨a,U⟩
  · simp [WeightH] at hU
  rcases U with _ | ⟨b,U⟩
  · simp [WeightH] at hU
  rcases U with _ | ⟨c,U⟩
  · rw [indexSubsetSum_two_eq_zero hU]
    simpa only [neg_zero] using sourceRankHeight_nonneg [a,b].length
  rcases U with _ | ⟨d,U⟩
  · simpa [sourceRankHeight] using indexSubsetSum_three_loss_le_two hU
  rcases U with _ | ⟨e,U⟩
  · simpa [sourceRankHeight] using indexSubsetSum_four_loss_le_four hU
  rcases U with _ | ⟨f,U⟩
  · simpa [sourceRankHeight] using indexSubsetSum_five_loss_le_72_fifths hU
  rcases U with _ | ⟨g,U⟩
  · simpa [sourceRankHeight] using indexSubsetSum_six_loss_le_31 hU
  rcases U with _ | ⟨h,U⟩
  · simpa [sourceRankHeight] using indexSubsetSum_seven_loss_le_548_fifths hU
  simp only [List.length_cons] at hlen
  omega

theorem actualSource_abs_le_rank_height (s : Shell) (N n : ℕ) :
    |actualSource s N n| ≤ Real.log n * sourceRankHeight n.primeFactorsList.length := by
  by_cases hF : actualSource s N n = 0
  · rw [hF,abs_zero]
    exact mul_nonneg (Real.log_natCast_nonneg n) (sourceRankHeight_nonneg _)
  · have hE := (actualSource_support s N n hF).2.2
    have hw : |integerWeight n| ≤ sourceRankHeight n.primeFactorsList.length := by
      by_cases hp : n.Prime
      · have hlen : n.primeFactorsList.length = 1 := by
          simpa only [ArithmeticFunction.cardFactors_apply] using
            (ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp)
        rw [integerWeight_prime hp,hlen]
        norm_num [sourceRankHeight]
      · have hn := actualSource_nonzero_gt_one s N n hF
        have hrough := actualSource_nonzero_rough s N n hF
        have hsq := actualSource_nonzero_squarefree s N n hF
        have hcoag := (sourceRegion_not_prime s N n hE hp).1.2.2
        have hU := logVector_weightH_of_rough_composite n hn hrough hcoag hp
        rw [integerWeight_eq_indexSubsetSum_of_rough_squarefree n hn hrough hsq,
          abs_of_nonpos (weight_sign hU)]
        simpa only [logVector_length] using indexSubsetSum_loss_le_rank_height hU
    unfold actualSource
    split
    · rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact mul_le_mul_of_nonneg_left hw (Real.log_natCast_nonneg n)
    · simpa using mul_nonneg (Real.log_natCast_nonneg n) (sourceRankHeight_nonneg n.primeFactorsList.length)

theorem weightH_seven_sevenths : WeightH [1/7,1/7,1/7,1/7,1/7,1/7,1/7] := by
  have hA : AtomRegion [1/7,1/7,1/7,1/7,1/7,1/7,1/7] := by
    norm_num [AtomRegion, WeightLow, weightTheta, weightNu, List.sublists_cons]
  exact ⟨⟨_,hA,isCoagulation_refl _⟩,by norm_num [weightNu],by simp⟩

theorem geometric_source_height_is_sharp (C : ℝ)
    (hC : ∀ U : List ℝ, WeightH U → |indexSubsetSum U| ≤ C) : (548/5 : ℝ) ≤ C := by
  have h := hC _ weightH_seven_sevenths
  have hv := indexSubsetSum_seven_eq_neg_548_fifths_of_large weightH_seven_sevenths
    (by norm_num)
  rw [hv] at h
  norm_num at h
  exact h

#print axioms geometric_source_height_is_sharp
#print axioms indexSubsetSum_five_loss_le_72_fifths
#print axioms actualSource_abs_le_rank_height
end GoldbachChowla
