import GoldbachChowla.Weight.PolyhedralDomainCoagulation

/-! A bounded atom witness for the actual coagulation domain. Greedy
compression retains every atom with multiplicity and keeps every new atom
below 13/24. This is the finite-dimensional reduction needed before a finite
polyhedral description of the actual source labels. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

def GoodAtomList (G : List ℝ) : Prop := ∀ a ∈ G, 0 < a ∧ a < 13/24

theorem atom_chunk_split (G : List ℝ) (hG : GoodAtomList G) :
    ∃ (S : List ℝ) (C : List (List ℝ)),
      (S ++ C.flatten).Perm G ∧ 0 ≤ S.sum ∧ S.sum < 13/48 ∧
        ∀ B ∈ C, 13/48 ≤ B.sum ∧ B.sum < 13/24 := by
  induction G with
  | nil => exact ⟨[],[],by simp,by simp,by norm_num,by simp⟩
  | cons a G ih =>
    have ha := hG a (by simp)
    have htail : GoodAtomList G := fun b hb => hG b (by simp [hb])
    obtain ⟨S,C,hp,hS0,hS,hC⟩ := ih htail
    by_cases hlarge : 13/48 ≤ a
    · refine ⟨S,[a]::C,?_,hS0,hS,?_⟩
      · simpa only [List.flatten_cons,List.singleton_append] using
          (List.perm_middle.trans (hp.cons a))
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · simpa using (show 13/48 ≤ a ∧ a < 13/24 from ⟨hlarge,ha.2⟩)
        · exact hC B hB
    · by_cases hnew : a+S.sum < 13/48
      · refine ⟨a::S,C,?_,?_,?_,hC⟩
        · simpa only [List.cons_append] using hp.cons a
        · simpa only [List.sum_cons] using add_nonneg ha.1.le hS0
        · simpa only [List.sum_cons] using hnew
      · refine ⟨[],(a::S)::C,?_,by simp,by norm_num,?_⟩
        · simpa only [List.nil_append,List.flatten_cons,List.cons_append] using hp.cons a
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hB
          · simp only [List.sum_cons]
            constructor <;> linarith
          · exact hC B hB

theorem atom_compression_blocks (G : List ℝ) (hG : GoodAtomList G) :
    ∃ C : List (List ℝ), C.flatten.Perm G ∧
      (∀ B ∈ C, B ≠ [] ∧ 0 < B.sum ∧ B.sum < 13/24) ∧
      13*(C.length : ℝ) ≤ 13+48*G.sum := by
  obtain ⟨S,L,hp,hS0,hS,hL⟩ := atom_chunk_split G hG
  let C := if S = [] then L else S::L
  have hperm : C.flatten.Perm G := by
    dsimp only [C]
    split_ifs with hs
    · simpa only [hs,List.nil_append] using hp
    · exact hp
  have hlen : (C.length : ℝ) ≤ (L.length : ℝ)+1 := by
    dsimp only [C]
    split_ifs
    · linarith
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have hsumL : (L.length : ℝ)*(13/48) ≤ (L.map List.sum).sum := by
    have hh := List.length_nsmul_le_sum (L.map List.sum) (13/48 : ℝ) (by
      intro x hx
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
      exact (hL B hB).1)
    simpa only [List.length_map,nsmul_eq_mul] using hh
  have hsum : S.sum+(L.map List.sum).sum = G.sum := by
    simpa only [List.sum_append,List.sum_flatten] using hp.sum_eq
  refine ⟨C,hperm,?_,?_⟩
  · intro B hB
    have hcase : B = S ∧ S ≠ [] ∨ B ∈ L := by
      dsimp only [C] at hB
      split_ifs at hB with hs
      · exact Or.inr hB
      · rcases List.mem_cons.mp hB with h | h
        · exact Or.inl ⟨h,hs⟩
        · exact Or.inr h
    have hne : B ≠ [] := by
      rcases hcase with ⟨rfl,hs⟩ | hB
      · exact hs
      · intro hz
        have hh := (hL B hB).1
        simp only [hz,List.sum_nil] at hh
        linarith
    refine ⟨hne,?_,?_⟩
    · apply List.sum_pos B _ hne
      intro a ha
      have hmem : a ∈ C.flatten := List.mem_flatten.mpr ⟨B,hB,ha⟩
      exact (hG a (hperm.mem_iff.mp hmem)).1
    · rcases hcase with ⟨rfl,_⟩ | hB
      · linarith
      · exact (hL B hB).2
  · nlinarith

def atomCompressionBlocks (G : List ℝ) : List (List ℝ) :=
  if h : GoodAtomList G then (atom_compression_blocks G h).choose else []

theorem atomCompressionBlocks_spec (G : List ℝ) (hG : GoodAtomList G) :
    (atomCompressionBlocks G).flatten.Perm G ∧
      (∀ B ∈ atomCompressionBlocks G, B ≠ [] ∧ 0 < B.sum ∧ B.sum < 13/24) ∧
      13*((atomCompressionBlocks G).length : ℝ) ≤ 13+48*G.sum := by
  unfold atomCompressionBlocks
  rw [dif_pos hG]
  exact (atom_compression_blocks G hG).choose_spec

theorem atomRegion_of_coagulation_bounded {U : List ℝ}
    (hU : CoagulationRegion U) (hbound : ∀ u ∈ U, u < 13/24) : AtomRegion U := by
  refine ⟨coagulationRegion_sum hU,?_,?_⟩
  · intro u hu
    exact ⟨coagulationRegion_entries_pos hU u hu,hbound u hu⟩
  · intro V hV
    exact coagulation_original_band hU (List.mem_sublists.mp hV).subperm

theorem compressed_blocks_flatten_perm (groups : List (List ℝ))
    (hgood : ∀ G ∈ groups, GoodAtomList G) :
    ((groups.map atomCompressionBlocks).flatten).flatten.Perm groups.flatten := by
  induction groups with
  | nil => simp
  | cons G groups ih =>
    have hG := atomCompressionBlocks_spec G (hgood G (by simp))
    have ht : ∀ H ∈ groups, GoodAtomList H := fun H hH => hgood H (by simp [hH])
    simpa only [List.map_cons,List.flatten_cons,List.flatten_append] using hG.1.append (ih ht)

theorem compressed_groups_length (groups : List (List ℝ))
    (hgood : ∀ G ∈ groups, GoodAtomList G) :
    13*(((groups.map (fun G => (atomCompressionBlocks G).map List.sum)).flatten).length : ℝ) ≤
      13*(groups.length : ℝ)+48*groups.flatten.sum := by
  induction groups with
  | nil => simp
  | cons G groups ih =>
    have hG := (atomCompressionBlocks_spec G (hgood G (by simp))).2.2
    have ht : ∀ H ∈ groups, GoodAtomList H := fun H hH => hgood H (by simp [hH])
    have hi := ih ht
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_map,
      List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_append] at hi ⊢
    linarith

/-- The actual output admits at most its number of groups plus three atoms.
The witness retains the original strict atom inequalities and all subset
band conditions. No countable-union approximation is used. -/
theorem exists_bounded_coagulation_groups {U : List ℝ} (hU : CoagulationRegion U) :
    ∃ groups : List (List ℝ), (∀ G ∈ groups, G ≠ []) ∧
      AtomRegion groups.flatten ∧ groups.map List.sum = U ∧
      groups.flatten.length ≤ U.length+3 := by
  obtain ⟨groups,hne,hA,hgroups⟩ := (coagulationRegion_iff_groups U).mp hU
  have hgood : ∀ G ∈ groups, GoodAtomList G := by
    intro G hG a ha
    exact hA.2.1 a (List.mem_flatten.mpr ⟨G,hG,ha⟩)
  let chunks := (groups.map atomCompressionBlocks).flatten
  let newGroups := groups.map (fun G => (atomCompressionBlocks G).map List.sum)
  have hflat : newGroups.flatten = chunks.map List.sum := by
    simp only [newGroups,chunks,List.map_flatten,List.map_map,Function.comp_def]
  have hchunk (B : List ℝ) (hB : B ∈ chunks) :
      B ≠ [] ∧ 0 < B.sum ∧ B.sum < 13/24 := by
    obtain ⟨C,hC,hB⟩ := List.mem_flatten.mp hB
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hC
    exact (atomCompressionBlocks_spec G (hgood G hG)).2.1 B hB
  have hnewCoag : CoagulationRegion newGroups.flatten := by
    refine ⟨groups.flatten,hA,chunks,?_,compressed_blocks_flatten_perm groups hgood,?_⟩
    · exact fun B hB => (hchunk B hB).1
    · rw [hflat]
  have hnewAtom : AtomRegion newGroups.flatten := by
    apply atomRegion_of_coagulation_bounded hnewCoag
    intro u hu
    rw [hflat] at hu
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hu
    exact (hchunk B hB).2.2
  have hsums : newGroups.map List.sum = U := by
    rw [← hgroups]
    unfold newGroups
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro G hG
    have hp := (atomCompressionBlocks_spec G (hgood G hG)).1.sum_eq
    simpa only [List.sum_flatten] using hp
  have hnewNe : ∀ G ∈ newGroups, G ≠ [] := by
    intro G hG
    obtain ⟨H,hH,rfl⟩ := List.mem_map.mp hG
    have hp := (atomCompressionBlocks_spec H (hgood H hH)).1.sum_eq
    have hpos : 0 < H.sum := List.sum_pos H (fun a ha => (hgood H hH a ha).1) (hne H hH)
    intro hz
    have hzero : (atomCompressionBlocks H).flatten.sum = 0 := by
      rw [List.sum_flatten,hz,List.sum_nil]
    linarith
  refine ⟨newGroups,hnewNe,hnewAtom,hsums,?_⟩
  have hb := compressed_groups_length groups hgood
  have hlen : groups.length = U.length := by
    simpa only [List.length_map] using congrArg List.length hgroups
  have htotal : groups.flatten.sum = 1 := hA.1
  change 13*(newGroups.flatten.length : ℝ) ≤ 13*(groups.length : ℝ)+48*groups.flatten.sum at hb
  rw [htotal] at hb
  have hbNat : 13*newGroups.flatten.length ≤ 13*groups.length+48 := by exact_mod_cast hb
  omega

theorem coagulation_coordinate_representation_bounded {k : ℕ} (y : Fin k → ℝ) :
    CoagulationRegion (List.ofFn y) ↔
      ∃ (m : ℕ) (_ : m ≤ k+3) (S : List (List (Fin m))) (x : Fin m → ℝ),
        IndexGrouping S ∧ S.length = k ∧
        x ∈ atomCoordinateDomain m ∧ coagulationMap k S x = y := by
  constructor
  · intro hy
    obtain ⟨groups,hne,hA,hgroups,hbound⟩ := exists_bounded_coagulation_groups hy
    obtain ⟨m,S,x,hS,hlen,hvals,hatoms⟩ := exists_indexGrouping groups hne
    have hm : m ≤ k+3 := by
      have hmEq : m = groups.flatten.length := by
        simpa only [List.length_ofFn] using congrArg List.length hatoms
      simpa only [hmEq,List.length_ofFn] using hbound
    have hk : S.length = k := by
      have hh := congrArg List.length hgroups
      simpa only [List.length_map,List.length_ofFn,← hlen] using hh
    refine ⟨m,hm,S,x,hS,hk,?_,List.ofFn_injective ?_⟩
    · change AtomRegion (List.ofFn x)
      rwa [hatoms]
    · rw [coagulationMap_ofFn S x hk.ge]
      have heq : S.map (fun I => (I.map x).sum) = List.ofFn y := by
        rw [← hgroups,← hvals]
        simp only [List.map_map,Function.comp_def]
      rw [heq]
      simp
  · rintro ⟨m,_,S,x,hS,hlen,hx,heq⟩
    exact (coagulation_coordinate_representation y).mpr ⟨m,S,x,hS,hlen,hx,heq⟩

end GoldbachChowla
