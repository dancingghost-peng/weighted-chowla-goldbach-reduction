import GoldbachChowla.Analytic.ExplicitWeightFiniteAffine
import GoldbachChowla.Analytic.FiniteAffineRegularity
import GoldbachChowla.Weight.Density

/-! Exact affine cells and boundary control for the actual sorted density
domains, and finite affine level sets for their signed subset charge. -/
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators

namespace GoldbachChowla

theorem rough_affineList_finiteAffineUnion {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineUnion {x : Fin m → ℝ | ∀ v ∈ L.map (fun f => f x), weightNu ≤ v} := by
  have hh := finiteAffineUnion_list_forall L
    (fun f => {x : Fin m → ℝ | weightNu ≤ f x})
    (fun f _ => finiteAffineUnion_le (AffineMap.const ℝ (Fin m → ℝ) weightNu) f)
  simpa only [Set.mem_ofPred_eq,List.forall_mem_map] using hh

theorem weightH_affineList_finiteAffineUnion {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineUnion {x : Fin m → ℝ | WeightH (L.map (fun f => f x))} := by
  by_cases hlen : 2 ≤ L.length
  · have hh := (coagulationRegion_affineList_finiteAffineUnion L).inter
      (rough_affineList_finiteAffineUnion L)
    simpa only [WeightH,List.length_map,hlen,and_true,Set.inter_def,Set.mem_ofPred_eq] using hh
  · simpa only [WeightH,List.length_map,hlen,and_false,Set.ofPred_false] using
      (finiteAffineUnion_empty : FiniteAffineUnion (∅ : Set (Fin m → ℝ)))

theorem sorted_affineList_finiteAffineUnion {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineUnion {x : Fin m → ℝ | (L.map (fun f => f x)).Pairwise (· ≤ ·)} := by
  induction L with
  | nil => simpa using (finiteAffineUnion_univ : FiniteAffineUnion (Set.univ : Set (Fin m → ℝ)))
  | cons f L ih =>
    have hall := finiteAffineUnion_list_forall L
      (fun g => {x : Fin m → ℝ | f x ≤ g x}) (fun g _ => finiteAffineUnion_le f g)
    simpa only [List.map_cons,List.pairwise_cons,List.forall_mem_map,Set.inter_def,
      Set.mem_ofPred_eq] using hall.inter ih

def projectionAffineList (r : ℕ) : List ((Fin r → ℝ) →ᵃ[ℝ] ℝ) :=
  List.ofFn (fun i : Fin r => AffineMap.proj i) ++
    [AffineMap.const ℝ (Fin r → ℝ) 1 - (List.ofFn (fun i : Fin r => AffineMap.proj i)).sum]

theorem projectionAffineList_eval (r : ℕ) (x : Fin r → ℝ) :
    (projectionAffineList r).map (fun f => f x) = projectionVector r x := by
  have hs : (List.ofFn (fun i : Fin r =>
      (AffineMap.proj i : (Fin r → ℝ) →ᵃ[ℝ] ℝ))).sum x = ∑ i, x i := by
    rw [affineListSum_apply,List.map_ofFn]
    simp only [Function.comp_def,AffineMap.proj_apply,List.sum_ofFn]
  simp only [projectionAffineList,projectionVector,List.map_append,List.map_ofFn,
    List.map_singleton,Function.comp_def,AffineMap.proj_apply,AffineMap.coe_sub,
    Pi.sub_apply,AffineMap.const_apply,hs]

theorem actualDensityDomain_finiteAffineUnion (r : ℕ) :
    FiniteAffineUnion {x : Fin r → ℝ | actualDensityDomain r x} := by
  have hh := (weightH_affineList_finiteAffineUnion (projectionAffineList r)).inter
    (sorted_affineList_finiteAffineUnion (projectionAffineList r))
  simpa only [Set.inter_def,Set.mem_ofPred_eq,projectionAffineList_eval,actualDensityDomain] using hh

theorem actualDensityDomain_finiteAffineBoundary (r : ℕ) :
    FiniteAffineBoundary {x : Fin r → ℝ | actualDensityDomain r x} :=
  (actualDensityDomain_finiteAffineUnion r).finiteAffineBoundary

theorem actualDensityDomain_volume_frontier (r : ℕ) :
    MeasureTheory.volume (frontier {x : Fin r → ℝ | actualDensityDomain r x}) = 0 :=
  (actualDensityDomain_finiteAffineUnion r).volume_frontier

theorem projectionSubsetCharge_finiteAffineSimple (r : ℕ) :
    FiniteAffineSimple (fun x : Fin r → ℝ => indexSubsetSum (projectionVector r x)) := by
  simpa only [projectionAffineList_eval] using
    indexSubsetSum_affineList_finiteAffineSimple (projectionAffineList r)

end GoldbachChowla
