import GoldbachChowla.Analytic.CoagulationFiniteWitness
import Mathlib.Data.Set.Finite.List

/-! The bounded atom witness gives a genuinely finite collection of indexed
shapes in every fixed output dimension. Repeated real coordinates are still
represented by distinct atom indices. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem list_lift_bounded_length {α : Type*} (S : List (List α)) (m : ℕ)
    (hS : ∀ I ∈ S, I.length ≤ m) :
    ∃ T : List {I : List α // I.length ≤ m}, T.map Subtype.val = S := by
  induction S with
  | nil => exact ⟨[],rfl⟩
  | cons I S ih =>
    obtain ⟨T,hT⟩ := ih (fun J hJ => hS J (by simp [hJ]))
    refine ⟨⟨I,hS I (by simp)⟩::T,?_⟩
    simpa only [List.map_cons,hT]

theorem finite_indexGroupings (m k : ℕ) :
    {S : List (List (Fin m)) | IndexGrouping S ∧ S.length = k}.Finite := by
  let B := {I : List (Fin m) // I.length ≤ m}
  haveI : Finite B := (List.finite_length_le (Fin m) m).to_subtype
  let f : List B → List (List (Fin m)) := List.map Subtype.val
  have hfinite : (f '' {T : List B | T.length = k}).Finite :=
    (List.finite_length_eq B k).image f
  apply hfinite.subset
  intro S hS
  obtain ⟨hgroup,hlen⟩ := hS
  have hflat : S.flatten.length = m := by
    simpa only [List.length_finRange] using hgroup.2.length_eq
  have hentry : ∀ I ∈ S, I.length ≤ m := by
    intro I hI
    exact (List.sublist_flatten_of_mem hI).length_le.trans hflat.le
  obtain ⟨T,hT⟩ := list_lift_bounded_length S m hentry
  refine ⟨T,?_,hT⟩
  change T.length = k
  have hh := congrArg List.length hT
  simpa only [List.length_map,hlen] using hh

def CoagulationShape (k : ℕ) :=
  Σ m : Fin (k+4), {S : List (List (Fin m.val)) // IndexGrouping S ∧ S.length = k}

instance finite_coagulationShape (k : ℕ) : Finite (CoagulationShape k) := by
  haveI (m : Fin (k+4)) :
      Finite {S : List (List (Fin m.val)) // IndexGrouping S ∧ S.length = k} :=
    (finite_indexGroupings m.val k).to_subtype
  unfold CoagulationShape
  infer_instance

theorem coagulation_coordinate_representation_finite {k : ℕ} (y : Fin k → ℝ) :
    CoagulationRegion (List.ofFn y) ↔
      ∃ (shape : CoagulationShape k) (x : Fin shape.1.val → ℝ),
        x ∈ atomCoordinateDomain shape.1.val ∧
          coagulationMap k shape.2.val x = y := by
  rw [coagulation_coordinate_representation_bounded]
  constructor
  · rintro ⟨m,hm,S,x,hS,hlen,hx,heq⟩
    exact ⟨⟨⟨m,by omega⟩,⟨S,hS,hlen⟩⟩,x,hx,heq⟩
  · rintro ⟨⟨m,S⟩,x,hx,heq⟩
    exact ⟨m.val,by have := m.isLt; omega,S.val,x,S.property.1,S.property.2,hx,heq⟩

theorem coagulation_coordinate_eq_finite_union (k : ℕ) :
    {y : Fin k → ℝ | CoagulationRegion (List.ofFn y)} =
      ⋃ shape : CoagulationShape k,
        coagulationMap k shape.2.val '' atomCoordinateDomain shape.1.val := by
  ext y
  simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_image]
  exact coagulation_coordinate_representation_finite y

end GoldbachChowla
