import GoldbachChowla.Analytic.CoagulationFiniteShapes
import GoldbachChowla.Analytic.FiniteAffineUnions

/-! The actual strict atom region is a finite union of affine cells.
All subset conditions are retained, including their exact strict faces.
There is no replacement by a measurable or closed enlargement. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem finiteAffineUnion_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) : FiniteAffineUnion {x : E | 0 < f x} := by
  simpa [affineCell] using finiteAffineUnion_cell ({f} : Finset (E →ᵃ[ℝ] ℝ)) ∅

theorem finiteAffineUnion_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) : FiniteAffineUnion {x : E | f x = 0} := by
  simpa [affineCell] using finiteAffineUnion_cell (∅ : Finset (E →ᵃ[ℝ] ℝ)) {f}

theorem finiteAffineUnion_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E →ᵃ[ℝ] ℝ) : FiniteAffineUnion {x : E | f x < g x} := by
  have hh := finiteAffineUnion_pos (g-f)
  have heq : {x : E | 0 < (g-f) x} = {x : E | f x < g x} := by
    ext x
    change 0 < g x-f x ↔ f x < g x
    exact sub_pos
  rwa [heq] at hh

theorem finiteAffineUnion_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E →ᵃ[ℝ] ℝ) : FiniteAffineUnion {x : E | f x = g x} := by
  have hh := finiteAffineUnion_zero (f-g)
  have heq : {x : E | (f-g) x = 0} = {x : E | f x = g x} := by
    ext x
    change f x-g x = 0 ↔ f x = g x
    exact sub_eq_zero
  rwa [heq] at hh

def indexSumAffine {m : ℕ} (I : List (Fin m)) : (Fin m → ℝ) →ᵃ[ℝ] ℝ :=
  (I.map (fun i => (AffineMap.proj i : (Fin m → ℝ) →ᵃ[ℝ] ℝ))).sum

theorem indexSumAffine_apply {m : ℕ} (I : List (Fin m)) (x : Fin m → ℝ) :
    indexSumAffine I x = (I.map x).sum := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    change ((AffineMap.proj i : (Fin m → ℝ) →ᵃ[ℝ] ℝ)+indexSumAffine I) x =
      x i+(I.map x).sum
    rw [AffineMap.coe_add,Pi.add_apply,ih]
    rfl

theorem indexSumAffine_finRange {m : ℕ} (x : Fin m → ℝ) :
    indexSumAffine (List.finRange m) x = (List.ofFn x).sum := by
  rw [indexSumAffine_apply,List.ofFn_eq_map]

theorem atomCoordinateDomain_iff_finite_constraints (m : ℕ) (x : Fin m → ℝ) :
    x ∈ atomCoordinateDomain m ↔
      ((∀ i : Fin m, 0 < x i ∧ x i < 13/24) ∧
        ∀ I ∈ (List.finRange m).sublists,
          (I.map x).sum < weightTheta ∨ weightTheta+weightNu < (I.map x).sum) ∧
        (List.ofFn x).sum = 1 := by
  constructor
  · rintro ⟨hsum,hpos,hband⟩
    refine ⟨⟨?_,?_⟩,hsum⟩
    · intro i
      exact hpos (x i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro I hI
      have hs : (I.map x).Sublist (List.ofFn x) := by
        rw [List.ofFn_eq_map]
        exact (List.mem_sublists.mp hI).map x
      exact hband _ (List.mem_sublists.mpr hs)
  · rintro ⟨⟨hpos,hband⟩,hsum⟩
    refine ⟨hsum,?_,?_⟩
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hpos i
    · intro V hV
      have hs := List.mem_sublists.mp hV
      rw [List.ofFn_eq_map] at hs
      obtain ⟨I,hI,rfl⟩ := List.sublist_map_iff.mp hs
      exact hband I (List.mem_sublists.mpr hI)

theorem atomCoordinateDomain_finiteAffineUnion (m : ℕ) :
    FiniteAffineUnion (atomCoordinateDomain m) := by
  let C : ℝ → ((Fin m → ℝ) →ᵃ[ℝ] ℝ) := AffineMap.const ℝ (Fin m → ℝ)
  have hcoord (i : Fin m) : FiniteAffineUnion {x : Fin m → ℝ | 0 < x i ∧ x i < 13/24} := by
    have hh := (finiteAffineUnion_pos (AffineMap.proj i : (Fin m → ℝ) →ᵃ[ℝ] ℝ)).inter
      (finiteAffineUnion_lt (AffineMap.proj i) (C (13/24)))
    simpa only [Set.inter_def,Set.mem_ofPred_eq,AffineMap.proj_apply,C,AffineMap.const_apply] using hh
  have hpos : FiniteAffineUnion {x : Fin m → ℝ | ∀ i : Fin m, 0 < x i ∧ x i < 13/24} := by
    have hh := finiteAffineUnion_finset_forall (Finset.univ : Finset (Fin m))
      (fun i => {x : Fin m → ℝ | 0 < x i ∧ x i < 13/24}) (fun i _ => hcoord i)
    simpa only [Finset.mem_univ,forall_const,Set.mem_ofPred_eq] using hh
  have hband (I : List (Fin m)) : FiniteAffineUnion {x : Fin m → ℝ |
      (I.map x).sum < weightTheta ∨ weightTheta+weightNu < (I.map x).sum} := by
    have hh := (finiteAffineUnion_lt (indexSumAffine I) (C weightTheta)).union
      (finiteAffineUnion_lt (C (weightTheta+weightNu)) (indexSumAffine I))
    simpa only [Set.union_def,Set.mem_ofPred_eq,C,AffineMap.const_apply,indexSumAffine_apply] using hh
  have hallband := finiteAffineUnion_list_forall (List.finRange m).sublists
    (fun I => {x : Fin m → ℝ | (I.map x).sum < weightTheta ∨ weightTheta+weightNu < (I.map x).sum})
    (fun I _ => hband I)
  have hsum : FiniteAffineUnion {x : Fin m → ℝ | (List.ofFn x).sum = 1} := by
    simpa only [indexSumAffine_finRange,C,AffineMap.const_apply] using
      finiteAffineUnion_eq (indexSumAffine (List.finRange m)) (C 1)
  have hh := (hpos.inter hallband).inter hsum
  simp only [Set.mem_ofPred_eq] at hh
  have heq : ({x : Fin m → ℝ | ∀ i : Fin m, 0 < x i ∧ x i < 13/24} ∩
      {x : Fin m → ℝ | ∀ I ∈ (List.finRange m).sublists,
        (I.map x).sum < weightTheta ∨ weightTheta+weightNu < (I.map x).sum}) ∩
      {x : Fin m → ℝ | (List.ofFn x).sum = 1} = atomCoordinateDomain m := by
    ext x
    exact (atomCoordinateDomain_iff_finite_constraints m x).symm
  rwa [heq] at hh

end GoldbachChowla
