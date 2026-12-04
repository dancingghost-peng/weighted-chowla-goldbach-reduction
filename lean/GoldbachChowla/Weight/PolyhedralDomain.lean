import GoldbachChowla.Weight.DomainEquivalence
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.SplitLengths
import Mathlib.Data.List.Perm.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The actual atom and coagulation domains are countable unions of compact
images. No uniform bound on the number of atoms is needed for this argument. -/
set_option autoImplicit false
noncomputable section
open Set Topology

namespace GoldbachChowla

theorem atomRegion_perm {A B : List ℝ} (hp : A.Perm B) :
    AtomRegion A ↔ AtomRegion B := by
  suffices ∀ {A B : List ℝ}, A.Perm B → AtomRegion A → AtomRegion B by
    exact ⟨this hp, this hp.symm⟩
  intro A B hp hA
  refine ⟨hp.sum_eq.symm.trans hA.1, ?_, ?_⟩
  · intro b hb
    exact hA.2.1 b (hp.mem_iff.mpr hb)
  · intro V hV
    have hs : V.Subperm A := (List.mem_sublists.mp hV).subperm.trans hp.symm.subperm
    rcases hs with ⟨V', hv, hs⟩
    have h := hA.2.2 V' (List.mem_sublists.mpr hs)
    simpa only [WeightLow, hv.sum_eq] using h

/-- Coagulations can be ordered to agree exactly with their output list. -/
theorem coagulationRegion_iff_groups (U : List ℝ) :
    CoagulationRegion U ↔ ∃ groups : List (List ℝ),
      (∀ G ∈ groups, G ≠ []) ∧ AtomRegion groups.flatten ∧
        groups.map List.sum = U := by
  constructor
  · rintro ⟨A, hA, groups, hne, hp, hsum⟩
    have hequiv := congrFun (congrFun
      (List.eq_map_comp_perm (List.sum : List ℝ → ℝ)) U) groups
    have h := Eq.mpr hequiv hsum.symm
    rcases h with ⟨groups', heq, hperm⟩
    refine ⟨groups', ?_, ?_, heq.symm⟩
    · intro G hG
      exact hne G (hperm.mem_iff.mp hG)
    · exact (atomRegion_perm (hperm.flatten.trans hp)).mpr hA
  · rintro ⟨groups, hne, hA, rfl⟩
    exact ⟨groups.flatten, hA, groups, hne, List.Perm.refl _, List.Perm.refl _⟩

/-- Subvectors may be placed at the start of an ordered coagulation. -/
theorem weightZ_iff_append (V : List ℝ) :
    WeightZ V ↔ ∃ W : List ℝ, CoagulationRegion (V ++ W) := by
  constructor
  · rintro ⟨U, hU, hs⟩
    rcases List.subperm_iff.mp hs with ⟨T, hTU, hVT⟩
    rcases hVT.exists_perm_append with ⟨W, hTW⟩
    exact ⟨W, coagulationRegion_perm (hTU.symm.trans hTW) hU⟩
  · rintro ⟨W, hW⟩
    exact ⟨V ++ W, hW, (List.sublist_append_left V W).subperm⟩

private theorem isOpen_list_constraints {X ι : Type*} [TopologicalSpace X]
    (L : List ι) (P : ι → X → Prop)
    (hP : ∀ i ∈ L, IsOpen {x | P i x}) : IsOpen {x | ∀ i ∈ L, P i x} := by
  induction L with
  | nil => simpa using (isOpen_univ : IsOpen (univ : Set X))
  | cons a L ih =>
    have ht := ih (fun i hi => hP i (by simp [hi]))
    simpa only [List.mem_cons, forall_eq_or_imp, setOf_and] using
      (hP a (by simp)).inter ht

private theorem continuous_index_list_sum {m : ℕ} (I : List (Fin m)) :
    Continuous (fun x : Fin m → ℝ => (I.map x).sum) := by
  induction I with
  | nil => simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0 : ℝ)))
  | cons i I ih =>
    simpa only [List.map_cons, List.sum_cons, Function.comp_def] using
      continuous_add.comp ((continuous_apply i).prodMk ih)

def atomCoordinateDomain (m : ℕ) : Set (Fin m → ℝ) := {x | AtomRegion (List.ofFn x)}

private theorem atomCoordinateDomain_eq (m : ℕ) : atomCoordinateDomain m =
    {x | (∀ i : Fin m, 0 < x i ∧ x i < 13 / 24) ∧
      ∀ I ∈ (List.finRange m).sublists,
        (I.map x).sum < weightTheta ∨ weightTheta + weightNu < (I.map x).sum} ∩
    {x | (List.ofFn x).sum = 1} := by
  ext x
  simp only [atomCoordinateDomain, AtomRegion, mem_setOf_eq, mem_inter_iff]
  constructor
  · rintro ⟨hsum, hpos, hband⟩
    refine ⟨⟨?_, ?_⟩, hsum⟩
    · intro i
      exact hpos (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · intro I hI
      have hs : (I.map x).Sublist (List.ofFn x) := by
        rw [List.ofFn_eq_map]
        exact (List.mem_sublists.mp hI).map x
      exact hband _ (List.mem_sublists.mpr hs)
  · rintro ⟨⟨hpos, hband⟩, hsum⟩
    refine ⟨hsum, ?_, ?_⟩
    · intro a ha
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      exact hpos i
    · intro V hV
      have hs := List.mem_sublists.mp hV
      rw [List.ofFn_eq_map] at hs
      rcases List.sublist_map_iff.mp hs with ⟨I, hI, rfl⟩
      exact hband I (List.mem_sublists.mpr hI)

theorem atomCoordinateDomain_isLocallyClosed (m : ℕ) :
    IsLocallyClosed (atomCoordinateDomain m) := by
  have h : ∀ i : Fin m, IsOpen {x : Fin m → ℝ | 0 < x i ∧ x i < 13 / 24} :=
    fun i => (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  have heq : {x : Fin m → ℝ | ∀ i : Fin m, 0 < x i ∧ x i < 13 / 24} =
      ⋂ i : Fin m, {x | 0 < x i ∧ x i < 13 / 24} := by
    ext x
    simp
  have hpos : IsOpen {x : Fin m → ℝ | ∀ i : Fin m, 0 < x i ∧ x i < 13 / 24} :=
    heq.symm ▸ isOpen_iInter_of_finite h
  have hband : IsOpen {x : Fin m → ℝ | ∀ I ∈ (List.finRange m).sublists,
      (I.map x).sum < weightTheta ∨ weightTheta + weightNu < (I.map x).sum} := by
    apply isOpen_list_constraints
    intro I _
    exact (isOpen_lt (continuous_index_list_sum I) continuous_const).union
      (isOpen_lt continuous_const (continuous_index_list_sum I))
  have hopen : IsOpen {x : Fin m → ℝ |
      (∀ i : Fin m, 0 < x i ∧ x i < 13 / 24) ∧
      ∀ I ∈ (List.finRange m).sublists,
        (I.map x).sum < weightTheta ∨ weightTheta + weightNu < (I.map x).sum} := by
    rw [Set.ofPred_and]
    exact hpos.inter hband
  have hsum : Continuous (fun x : Fin m → ℝ => (List.ofFn x).sum) := by
    simpa only [List.ofFn_eq_map] using continuous_index_list_sum (List.finRange m)
  rw [atomCoordinateDomain_eq]
  exact ⟨_, _, hopen, isClosed_eq hsum continuous_const, rfl⟩

/-- The strict atom inequalities cause no projection-measurability gap:
the atom domain is locally closed in a finite-dimensional real space. -/
theorem atomCoordinateDomain_isSigmaCompact (m : ℕ) :
    IsSigmaCompact (atomCoordinateDomain m) := by
  haveI : LocallyCompactSpace (atomCoordinateDomain m) :=
    (atomCoordinateDomain_isLocallyClosed m).locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

end GoldbachChowla
