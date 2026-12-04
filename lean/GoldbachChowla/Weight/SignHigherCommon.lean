import GoldbachChowla.Weight.SignFour

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem weightRaw_eq_base_of_all_large {U : List ℝ}
    (hlarge : ∀ u ∈ U, (1 / 8 : ℝ) < u) : weightRaw U = weightBase U := by
  have hs : weightSmallCoordinates U = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    simpa only [decide_eq_true_eq] using not_le.mpr (hlarge u hu)
  have hl : weightLargeCoordinates U = U := by
    apply List.filter_eq_self.mpr
    intro u hu
    simpa only [decide_eq_true_eq] using hlarge u hu
  simp [weightRaw, hs, hl]

theorem explicitWeight_zero_of_large_length_ge_four {U : List ℝ}
    (hlarge : ∀ u ∈ U, (1 / 8 : ℝ) < u) (hlen : 4 ≤ U.length) :
    explicitWeight U = 0 := by
  classical
  have hb : weightBase U = 0 := by
    simp [weightBase, show U.length ≠ 0 by omega, show U.length ≠ 1 by omega,
      show U.length ≠ 2 by omega, show U.length ≠ 3 by omega]
  unfold explicitWeight
  split
  · rw [weightRaw_eq_base_of_all_large hlarge, hb]
  · rfl

theorem indexSubsetSum_eq_degree_three {U : List ℝ}
    (hlarge : ∀ u ∈ U, (1 / 8 : ℝ) < u) :
    indexSubsetSum U =
      ((U.sublists.filter (fun V => decide (V.length ≤ 3))).map explicitWeight).sum := by
  have hz : ((U.sublists.filter (fun V => decide (¬V.length ≤ 3))).map explicitWeight).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    rcases List.mem_map.mp ha with ⟨V, hV, rfl⟩
    have hmem := List.mem_filter.mp hV
    have hs : V.Sublist U := List.mem_sublists.mp hmem.1
    have hlen : 4 ≤ V.length := by
      have := of_decide_eq_true hmem.2
      omega
    exact explicitWeight_zero_of_large_length_ge_four
      (fun v hv => hlarge v (hs.subset hv)) hlen
  have hsplit := List.sum_map_filter_add_sum_map_filter_not
    (fun V : List ℝ => V.length ≤ 3) explicitWeight U.sublists
  change _ + _ = indexSubsetSum U at hsplit
  rw [hz, add_zero] at hsplit
  exact hsplit.symm

theorem length_mul_lt_weight_sum (r : ℝ) (U : List ℝ) (hne : U ≠ [])
    (h : ∀ u ∈ U, r < u) : (U.length : ℝ) * r < U.sum := by
  induction U with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    have ha := h a (by simp)
    by_cases ht : t = []
    · subst t
      simpa using ha
    · have hb := ih ht (fun u hu => h u (by simp [hu]))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
      nlinarith

theorem weightLow_of_complement_length_ge_four {U V : List ℝ}
    (hU : CoagulationRegion U) (hlarge : ∀ u ∈ U, (1 / 8 : ℝ) < u)
    (hV : V.Sublist U) (hlen : V.length + 4 ≤ U.length) : WeightLow V := by
  rcases hV.exists_perm_append with ⟨W, hp⟩
  have hwlen : 4 ≤ W.length := by
    have hl := hp.length_eq
    simp only [List.length_append] at hl
    omega
  have hwsub : W.Subperm U :=
    (List.sublist_append_right V W).subperm.trans hp.symm.subperm
  have hwlarge : ∀ w ∈ W, (1 / 8 : ℝ) < w :=
    fun w hw => hlarge w (hwsub.subset hw)
  have hwne : W ≠ [] := by intro he; simp [he] at hwlen
  have hwlt := length_mul_lt_weight_sum (1 / 8) W hwne hwlarge
  have hwcast : (4 : ℝ) ≤ W.length := by exact_mod_cast hwlen
  have hsum : V.sum + W.sum = 1 := by
    have hs := hp.sum_eq
    rw [List.sum_append, coagulationRegion_sum hU] at hs
    exact hs.symm
  rcases low_or_high_of_coagulation hU hV.subperm with hl | hh
  · exact hl
  · unfold WeightHigh at hh
    nlinarith

theorem weightNu_le_of_large {a : ℝ} (ha : (1 / 8 : ℝ) < a) : weightNu ≤ a := by
  unfold weightNu
  linarith

theorem explicitWeight_complement_triples_eq_neg {a b c d e f : ℝ}
    (hZ1 : WeightZ [a, b, c]) (hZ2 : WeightZ [d, e, f])
    (ha : (1 / 8 : ℝ) < a) (hb : (1 / 8 : ℝ) < b) (hc : (1 / 8 : ℝ) < c)
    (hd : (1 / 8 : ℝ) < d) (he : (1 / 8 : ℝ) < e) (hf : (1 / 8 : ℝ) < f)
    (hsum : a + b + c + d + e + f = 1) :
    explicitWeight [a, b, c] + explicitWeight [d, e, f] = -16 / 5 := by
  have hbnd := low_or_high_of_weightZ hZ1
  rcases hbnd with hl | hh
  · have hl' : a + b + c < weightTheta := by simpa [WeightLow, add_assoc] using hl
    have hg := explicitWeight_triple_eq_neg hZ1
      (weightNu_le_of_large ha) (weightNu_le_of_large hb) (weightNu_le_of_large hc)
      ha hb hc hl'
    have hz : explicitWeight [d, e, f] = 0 := by
      apply explicitWeight_zero_of_not_low
      unfold WeightLow weightTheta
      simp only [List.sum_cons, List.sum_nil, add_zero]
      unfold weightTheta at hl'
      linarith
    rw [hg, hz, add_zero]
  · have hh' : (9 / 16 : ℝ) < a + b + c := by simpa [WeightHigh, add_assoc] using hh
    have hz : explicitWeight [a, b, c] = 0 := by
      apply explicitWeight_zero_of_not_low
      unfold WeightLow weightTheta
      simp only [List.sum_cons, List.sum_nil, add_zero]
      linarith
    have hl : d + e + f < weightTheta := by unfold weightTheta; linarith
    have hg := explicitWeight_triple_eq_neg hZ2
      (weightNu_le_of_large hd) (weightNu_le_of_large he) (weightNu_le_of_large hf)
      hd he hf hl
    rw [hz, hg, zero_add]

end GoldbachChowla
