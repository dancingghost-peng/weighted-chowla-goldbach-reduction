import GoldbachChowla.Analytic.FiniteAffineBoolean
import GoldbachChowla.Analytic.CoagulationSingleRemainder

/-! The exact low subvector domain, evaluated on any fixed affine list,
has a finite affine-cell description.  Its unrestricted omitted tail has
already been merged into the single actual remainder. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem affineListSum_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : List (E →ᵃ[ℝ] ℝ)) (x : E) : L.sum x = (L.map (fun f => f x)).sum := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    change (f+L.sum) x = f x+(L.map (fun f => f x)).sum
    rw [AffineMap.coe_add,Pi.add_apply,ih]

theorem coagulationRegion_affineList_finiteAffineUnion
    {m : ℕ} (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineUnion {x : Fin m → ℝ | CoagulationRegion (L.map (fun f => f x))} := by
  let coordinates : (Fin m → ℝ) →ᵃ[ℝ] (Fin L.length → ℝ) :=
    AffineMap.pi (fun i : Fin L.length => L[i.val])
  have hh := (coagulationCoordinateDomain_finiteAffineUnion L.length).preimage coordinates
  have heq : coordinates ⁻¹' {y : Fin L.length → ℝ | CoagulationRegion (List.ofFn y)} =
      {x : Fin m → ℝ | CoagulationRegion (L.map (fun f => f x))} := by
    ext x
    change CoagulationRegion (List.ofFn (coordinates x)) ↔
      CoagulationRegion (L.map (fun f => f x))
    rw [show List.ofFn (coordinates x) = L.map (fun f => f x) from
      List.ofFn_getElem_eq_map L (fun f => f x)]
  rwa [heq] at hh

theorem weightG1_affineList_finiteAffineUnion
    {m : ℕ} (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineUnion {x : Fin m → ℝ | WeightG1 (L.map (fun f => f x))} := by
  let C : ℝ → ((Fin m → ℝ) →ᵃ[ℝ] ℝ) := AffineMap.const ℝ (Fin m → ℝ)
  have hrough : FiniteAffineUnion {x : Fin m → ℝ |
      ∀ v ∈ L.map (fun f => f x), weightNu ≤ v} := by
    have hh := finiteAffineUnion_list_forall L
      (fun f => {x : Fin m → ℝ | weightNu ≤ f x})
      (fun f _ => finiteAffineUnion_le (C weightNu) f)
    simpa only [Set.mem_ofPred_eq,List.forall_mem_map] using hh
  have hlow : FiniteAffineUnion {x : Fin m → ℝ |
      WeightLow (L.map (fun f => f x))} := by
    simpa only [WeightLow,C,AffineMap.const_apply,affineListSum_apply] using
      finiteAffineUnion_lt L.sum (C weightTheta)
  have hrem : FiniteAffineUnion {x : Fin m → ℝ |
      CoagulationRegion (L.map (fun f => f x)++[1-(L.map (fun f => f x)).sum])} := by
    have hh := coagulationRegion_affineList_finiteAffineUnion (L++[C 1-L.sum])
    simpa only [List.map_append,List.map_singleton,AffineMap.coe_sub,Pi.sub_apply,
      C,AffineMap.const_apply,affineListSum_apply] using hh
  have hh := hrough.inter (hlow.inter hrem)
  have heq : {x : Fin m → ℝ | ∀ v ∈ L.map (fun f => f x), weightNu ≤ v} ∩
      ({x : Fin m → ℝ | WeightLow (L.map (fun f => f x))} ∩
        {x : Fin m → ℝ | CoagulationRegion
          (L.map (fun f => f x)++[1-(L.map (fun f => f x)).sum])}) =
      {x : Fin m → ℝ | WeightG1 (L.map (fun f => f x))} := by
    ext x
    exact (weightG1_iff_single_remainder (L.map (fun f => f x))).symm
  rwa [heq] at hh

theorem weightG1_coordinates_finiteAffineUnion (m : ℕ) :
    FiniteAffineUnion {x : Fin m → ℝ | WeightG1 (List.ofFn x)} := by
  have hh := weightG1_affineList_finiteAffineUnion
    (List.ofFn (fun i : Fin m => (AffineMap.proj i : (Fin m → ℝ) →ᵃ[ℝ] ℝ)))
  simpa only [List.map_ofFn,Function.comp_def,AffineMap.proj_apply] using hh

end GoldbachChowla
