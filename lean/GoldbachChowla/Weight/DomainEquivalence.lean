import GoldbachChowla.Weight.Geometry
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! The original supremum domain and the exact low-domain characterization.
The auxiliary supremum has a nonempty bounded candidate set whenever V is
an actual subvector. Positivity is derived from the atom/coagulation data,
not added as a separate assumption about the small coordinates. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

theorem coagulationRegion_entries_pos {U : List ℝ} (hU : CoagulationRegion U) :
    ∀ u ∈ U, 0 < u := by
  rcases hU with ⟨A, hA, groups, hne, hflat, hsum⟩
  intro u hu
  have humap : u ∈ groups.map List.sum := hsum.mem_iff.mpr hu
  rcases List.mem_map.mp humap with ⟨G, hG, hGu⟩
  have hGpos : ∀ a ∈ G, 0 < a := by
    intro a ha
    have hmem : a ∈ groups.flatten := List.mem_flatten.mpr ⟨G, hG, ha⟩
    exact (hA.2.1 a (hflat.mem_iff.mp hmem)).1
  have hsumpos : 0 < G.sum := List.sum_pos G hGpos (hne G hG)
  simpa only [hGu] using hsumpos

theorem weightZ_entries_pos {V : List ℝ} (hV : WeightZ V) :
    ∀ v ∈ V, 0 < v := by
  rcases hV with ⟨U, hU, hs⟩
  intro v hv
  exact coagulationRegion_entries_pos hU v (hs.subset hv)

theorem weightZ_sum_nonneg {V : List ℝ} (hV : WeightZ V) : 0 ≤ V.sum :=
  List.sum_nonneg (fun v hv => (weightZ_entries_pos hV v hv).le)

theorem weightZ_sum_le_one {V : List ℝ} (hV : WeightZ V) : V.sum ≤ 1 := by
  rcases hV with ⟨U, hU, V', hp, hs⟩
  have hsum : V'.sum ≤ U.sum :=
    hs.sum_le_sum (fun u hu => (coagulationRegion_entries_pos hU u hu).le)
  rw [hp.sum_eq, coagulationRegion_sum hU] at hsum
  exact hsum

/-- Adjoining any finite list of actual small coordinates preserves low total. -/
theorem weightLow_append_small {V T : List ℝ}
    (hV : WeightLow V) (hZ : WeightZ (V ++ T))
    (hT : ∀ t ∈ T, t < weightNu) : WeightLow (V ++ T) := by
  revert hZ hT
  induction T with
  | nil =>
      intro _ _
      simpa using hV
  | cons z T ih =>
      intro hZ hT
      have hZT : WeightZ (V ++ T) :=
        weightZ_sublist hZ ((List.sublist_cons_self z T).append_left V)
      have hsmallT : ∀ t ∈ T, t < weightNu :=
        fun t ht => hT t (List.mem_cons_of_mem z ht)
      have hlowT : WeightLow (V ++ T) := ih hZT hsmallT
      have hfront : WeightZ (z :: (V ++ T)) :=
        (weightZ_perm List.perm_middle).mp hZ
      have hzpos : 0 ≤ z := (weightZ_entries_pos hfront z (by simp)).le
      have hzsmall : z ≤ 1 / 8 := by
        have hz := hT z (by simp)
        unfold weightNu at hz
        linarith
      have hlowfront : WeightLow (z :: (V ++ T)) :=
        (low_stable_under_small_coordinate hzpos hzsmall hfront).mpr hlowT
      unfold WeightLow at hlowfront ⊢
      rw [List.perm_middle.sum_eq]
      exact hlowfront

def weightPsiCandidates (V : List ℝ) : Set ℝ :=
  {s | ∃ T : List ℝ, (∀ t ∈ T, t < weightNu) ∧ WeightZ (V ++ T) ∧ s = T.sum}

def weightPsi (V : List ℝ) : ℝ := sSup (weightPsiCandidates V)

def originalG1 (V : List ℝ) : Prop :=
  WeightZ V ∧ (∀ v ∈ V, weightNu ≤ v) ∧ V.sum + weightPsi V ≤ weightGamma

theorem zero_mem_weightPsiCandidates {V : List ℝ} (hV : WeightZ V) :
    (0 : ℝ) ∈ weightPsiCandidates V := by
  refine ⟨[], by simp, ?_, by simp⟩
  simpa using hV

theorem weightPsiCandidates_nonempty {V : List ℝ} (hV : WeightZ V) :
    (weightPsiCandidates V).Nonempty := ⟨0, zero_mem_weightPsiCandidates hV⟩

theorem weightPsiCandidates_bddAbove (V : List ℝ) :
    BddAbove (weightPsiCandidates V) := by
  refine ⟨1, ?_⟩
  intro s hs
  rcases hs with ⟨T, _, hZT, rfl⟩
  have hV : WeightZ V := weightZ_sublist hZT (List.sublist_append_left V T)
  have hnonneg := weightZ_sum_nonneg hV
  have hsum := weightZ_sum_le_one hZT
  rw [List.sum_append] at hsum
  linarith

theorem weightPsi_nonneg {V : List ℝ} (hV : WeightZ V) : 0 ≤ weightPsi V := by
  exact le_csSup (weightPsiCandidates_bddAbove V) (zero_mem_weightPsiCandidates hV)

theorem weightPsi_le_of_low {V : List ℝ} (hZ : WeightZ V) (hV : WeightLow V) :
    weightPsi V ≤ weightTheta - V.sum := by
  apply csSup_le (weightPsiCandidates_nonempty hZ)
  intro s hs
  rcases hs with ⟨T, hT, hZT, rfl⟩
  have hlo := weightLow_append_small hV hZT hT
  unfold WeightLow at hlo
  rw [List.sum_append] at hlo
  linarith

/-- Equation (6) is an equivalence with the original supremum definition. -/
theorem originalG1_iff_weightG1 (V : List ℝ) : originalG1 V ↔ WeightG1 V := by
  constructor
  · rintro ⟨hZ, hrough, hbound⟩
    refine ⟨hZ, hrough, ?_⟩
    have hpsi := weightPsi_nonneg hZ
    rcases low_or_high_of_weightZ hZ with hlo | hhi
    · exact hlo
    · unfold WeightHigh at hhi
      unfold weightGamma at hbound
      linarith
  · rintro ⟨hZ, hrough, hlo⟩
    refine ⟨hZ, hrough, ?_⟩
    have hpsi := weightPsi_le_of_low hZ hlo
    dsimp only [weightTheta, weightGamma] at hpsi ⊢
    linarith

end GoldbachChowla
