import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

def weightGamma : ℝ := 11 / 24
def weightTheta : ℝ := 7 / 16
def weightNu : ℝ := 1 / 16

def WeightLow (V : List ℝ) : Prop := V.sum < weightTheta
def WeightHigh (V : List ℝ) : Prop := 9 / 16 < V.sum

/-- The actual atom region. Empty and full sublists satisfy the displayed
    exclusion automatically, so including them changes no proper-subsum condition. -/
def AtomRegion (A : List ℝ) : Prop :=
  A.sum = 1 ∧ (∀ a ∈ A, 0 < a ∧ a < 13 / 24) ∧
    ∀ V ∈ A.sublists, WeightLow V ∨ weightTheta + weightNu < V.sum

/-- Nonempty groups use every atom exactly once; permutations retain multiplicity. -/
def IsCoagulation (A U : List ℝ) : Prop :=
  ∃ groups : List (List ℝ),
    (∀ G ∈ groups, G ≠ []) ∧ groups.flatten.Perm A ∧
      (groups.map List.sum).Perm U

def CoagulationRegion (U : List ℝ) : Prop :=
  ∃ A : List ℝ, AtomRegion A ∧ IsCoagulation A U

/-- Subpermutations are index selections, allowing a reordering but no deletion
    of multiplicity. The coagulation region is permutation invariant. -/
def WeightZ (V : List ℝ) : Prop :=
  ∃ U : List ℝ, CoagulationRegion U ∧ V.Subperm U

/-- The exact low-domain characterization in equation (6) of the manuscript.
    This definition retains membership in the actual subvector region. -/
def WeightG1 (V : List ℝ) : Prop :=
  WeightZ V ∧ (∀ v ∈ V, weightNu ≤ v) ∧ WeightLow V

def WeightH (U : List ℝ) : Prop :=
  CoagulationRegion U ∧ (∀ u ∈ U, weightNu ≤ u) ∧ 2 ≤ U.length

theorem isCoagulation_refl (A : List ℝ) : IsCoagulation A A := by
  refine ⟨A.map (fun a => [a]), ?_, ?_, ?_⟩
  · simp
  · change (A.flatMap (fun a => [a])).Perm A
    simp
  · have heq : (A.map (fun a => [a])).map List.sum = A := by
      induction A with
      | nil => rfl
      | cons a t ih => simpa using congrArg (List.cons a) ih
    rw [heq]

theorem coagulationRegion_perm {U V : List ℝ} (h : U.Perm V)
    (hU : CoagulationRegion U) : CoagulationRegion V := by
  rcases hU with ⟨A, hA, groups, hne, hflat, hsum⟩
  exact ⟨A, hA, groups, hne, hflat, hsum.trans h⟩

theorem coagulationRegion_sum {U : List ℝ} (hU : CoagulationRegion U) : U.sum = 1 := by
  rcases hU with ⟨A, hA, groups, _, hflat, hsum⟩
  calc
    U.sum = (groups.map List.sum).sum := hsum.sum_eq.symm
    _ = groups.flatten.sum := List.sum_flatten.symm
    _ = A.sum := hflat.sum_eq
    _ = 1 := hA.1

theorem weightZ_of_coagulation {U : List ℝ} (hU : CoagulationRegion U) : WeightZ U :=
  ⟨U, hU, List.Subperm.refl _⟩

theorem weightZ_subperm {U V : List ℝ} (hU : WeightZ U)
    (hVU : V.Subperm U) : WeightZ V := by
  rcases hU with ⟨A, hA, hUA⟩
  exact ⟨A, hA, hVU.trans hUA⟩

theorem weightZ_sublist {U V : List ℝ} (hU : WeightZ U)
    (hVU : V.Sublist U) : WeightZ V := weightZ_subperm hU hVU.subperm

theorem weightZ_perm {U V : List ℝ} (h : U.Perm V) : WeightZ U ↔ WeightZ V := by
  constructor
  · exact fun hU => weightZ_subperm hU h.symm.subperm
  · exact fun hV => weightZ_subperm hV h.subperm

private theorem atom_band_subperm {A V : List ℝ} (hA : AtomRegion A)
    (hV : V.Subperm A) : WeightLow V ∨ weightTheta + weightNu < V.sum := by
  rcases hV with ⟨V', hp, hs⟩
  have hb := hA.2.2 V' (List.mem_sublists.mpr hs)
  simpa only [WeightLow, hp.sum_eq] using hb

theorem coagulation_original_band {U V : List ℝ} (hU : CoagulationRegion U)
    (hV : V.Subperm U) : WeightLow V ∨ weightTheta + weightNu < V.sum := by
  rcases hU with ⟨A, hA, groups, _, hflat, hsum⟩
  have hvm : V.Subperm (groups.map List.sum) := hsum.subperm_left.mpr hV
  rcases hvm with ⟨V', hp, hs⟩
  rcases List.sublist_map_iff.mp hs with ⟨selected, hsel, heq⟩
  have hsa : selected.flatten.Subperm A := hsel.flatten.subperm.trans hflat.subperm
  have hb := atom_band_subperm hA hsa
  have hse : selected.flatten.sum = V.sum := by
    rw [List.sum_flatten, ← heq]
    exact hp.sum_eq
  simpa only [WeightLow, hse] using hb

theorem low_or_high_of_coagulation {U V : List ℝ} (hU : CoagulationRegion U)
    (hV : V.Subperm U) : WeightLow V ∨ WeightHigh V := by
  rcases coagulation_original_band hU hV with hlo | hhi
  · exact Or.inl hlo
  · rcases hV with ⟨V', hp, hs⟩
    rcases hs.exists_perm_append with ⟨W, hUW⟩
    have hW : W.Subperm U :=
      (List.sublist_append_right V' W).subperm.trans hUW.symm.subperm
    have htot : V.sum + W.sum = 1 := by
      have h := hUW.sum_eq
      rw [List.sum_append, hp.sum_eq] at h
      linarith [coagulationRegion_sum hU]
    rcases coagulation_original_band hU hW with hwlo | hwhi
    · right
      unfold WeightLow weightTheta at hwlo
      unfold WeightHigh
      linarith
    · unfold weightTheta weightNu at hhi hwhi
      linarith

theorem low_or_high_of_weightZ {V : List ℝ} (hV : WeightZ V) :
    WeightLow V ∨ WeightHigh V := by
  rcases hV with ⟨U, hU, hs⟩
  exact low_or_high_of_coagulation hU hs

theorem low_stable_under_small_coordinate {z : ℝ} {V : List ℝ}
    (hz : 0 ≤ z) (hzsmall : z ≤ 1 / 8) (hZ : WeightZ (z :: V)) :
    WeightLow (z :: V) ↔ WeightLow V := by
  constructor
  · intro h
    unfold WeightLow at h ⊢
    simp only [List.sum_cons] at h
    linarith
  · intro h
    rcases low_or_high_of_weightZ hZ with hl | hh
    · exact hl
    · unfold WeightLow weightTheta at h
      unfold WeightHigh at hh
      simp only [List.sum_cons] at hh
      linarith

theorem atomRegion_thirds : AtomRegion [1 / 3, 1 / 3, 1 / 3] := by
  norm_num [AtomRegion, WeightLow, weightTheta, weightNu, List.sublists_cons]

theorem weightZ_empty : WeightZ [] := by
  refine ⟨[1 / 3, 1 / 3, 1 / 3], ?_, List.nil_subperm⟩
  exact ⟨_, atomRegion_thirds, isCoagulation_refl _⟩

theorem weightG1_empty : WeightG1 [] := by
  exact ⟨weightZ_empty, by simp, by norm_num [WeightLow, weightTheta]⟩

end GoldbachChowla
