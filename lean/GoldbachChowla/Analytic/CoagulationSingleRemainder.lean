import GoldbachChowla.Analytic.CoagulationFiniteWitness

/-! On the actual low subvector domain, an arbitrary omitted tail may be
coagulated into one positive remainder. Thus the subvector predicate needs
only one extra output coordinate before bounded-atom elimination. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem coagulationRegion_merge_tail {V W : List ℝ}
    (h : CoagulationRegion (V++W)) (hW : W ≠ []) :
    CoagulationRegion (V++[W.sum]) := by
  obtain ⟨groups,hne,hA,hsum⟩ := (coagulationRegion_iff_groups (V++W)).mp h
  let P := groups.take V.length
  let Q := groups.drop V.length
  have hP : P.map List.sum = V := by
    dsimp only [P]
    rw [List.map_take,hsum,List.take_left]
  have hQ : Q.map List.sum = W := by
    dsimp only [Q]
    rw [List.map_drop,hsum,List.drop_left]
  have hQne : Q ≠ [] := by
    intro hz
    exact hW (by simpa only [hz,List.map_nil] using hQ.symm)
  have hflatQ : Q.flatten ≠ [] := by
    intro hz
    obtain ⟨G,hG⟩ := List.exists_mem_of_ne_nil Q hQne
    have hGgroups : G ∈ groups := List.mem_of_mem_drop hG
    exact hne G hGgroups ((List.flatten_eq_nil_iff.mp hz) G hG)
  have hflatten : (P++[Q.flatten]).flatten = groups.flatten := by
    simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [← List.flatten_append]
    simp only [P,Q,List.take_append_drop]
  apply (coagulationRegion_iff_groups _).mpr
  refine ⟨P++[Q.flatten],?_,?_,?_⟩
  · intro G hG
    rcases List.mem_append.mp hG with hG | hG
    · exact hne G (List.mem_of_mem_take hG)
    · have hz : G = Q.flatten := List.mem_singleton.mp hG
      exact hz ▸ hflatQ
  · rwa [hflatten]
  · rw [List.map_append,List.map_singleton,hP,List.sum_flatten,hQ]

theorem weightZ_low_iff_coagulation_remainder (V : List ℝ) (hV : WeightLow V) :
    WeightZ V ↔ CoagulationRegion (V++[1-V.sum]) := by
  constructor
  · intro hZ
    obtain ⟨W,hW⟩ := (weightZ_iff_append V).mp hZ
    have hsum : V.sum+W.sum = 1 := by
      simpa only [List.sum_append] using coagulationRegion_sum hW
    have hne : W ≠ [] := by
      intro hz
      simp only [hz,List.sum_nil,add_zero] at hsum
      unfold WeightLow weightTheta at hV
      linarith
    have ht := coagulationRegion_merge_tail hW hne
    have hs : W.sum = 1-V.sum := by linarith
    simpa only [hs] using ht
  · intro h
    exact (weightZ_iff_append V).mpr ⟨[1-V.sum],h⟩

theorem weightG1_iff_single_remainder (V : List ℝ) :
    WeightG1 V ↔ (∀ v ∈ V, weightNu ≤ v) ∧ WeightLow V ∧
      CoagulationRegion (V++[1-V.sum]) := by
  constructor
  · rintro ⟨hZ,hr,hl⟩
    exact ⟨hr,hl,(weightZ_low_iff_coagulation_remainder V hl).mp hZ⟩
  · rintro ⟨hr,hl,hC⟩
    exact ⟨(weightZ_low_iff_coagulation_remainder V hl).mpr hC,hr,hl⟩

theorem weightG1_bounded_atom_witness {V : List ℝ} (hV : WeightG1 V) :
    ∃ groups : List (List ℝ), (∀ G ∈ groups, G ≠ []) ∧
      AtomRegion groups.flatten ∧ groups.map List.sum = V++[1-V.sum] ∧
      groups.flatten.length ≤ V.length+4 := by
  have hC := (weightZ_low_iff_coagulation_remainder V hV.2.2).mp hV.1
  obtain ⟨groups,hne,hA,hsum,hlen⟩ := exists_bounded_coagulation_groups hC
  refine ⟨groups,hne,hA,hsum,?_⟩
  simpa only [List.length_append,List.length_singleton] using hlen

end GoldbachChowla
