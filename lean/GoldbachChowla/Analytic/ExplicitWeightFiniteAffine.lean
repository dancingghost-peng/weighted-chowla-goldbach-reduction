import GoldbachChowla.Analytic.WeightFiniteAffine
import GoldbachChowla.Analytic.FiniteAffineSimple
import GoldbachChowla.Weight.ExplicitWeight

/-! Exact finite affine descriptions of the actual signed weight and all
its index-selected subset sums.  Scalar threshold faces are included in
the appropriate filter branch. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

attribute [local instance] Classical.propDecidable

theorem finiteAffineSimple_filtered_formula {m : ℕ}
    (F : List ℝ → ℝ)
    (hF : ∀ L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ),
      FiniteAffineSimple (fun x => F (L.map (fun f => f x))))
    (p : ℝ → Prop)
    (hp : ∀ f : (Fin m → ℝ) →ᵃ[ℝ] ℝ, FiniteAffineUnion {x | p (f x)})
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineSimple (fun x => F ((L.map (fun f => f x)).filter (fun v => decide (p v)))) := by
  have haux : ∀ L P : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ),
      FiniteAffineSimple (fun x => F (P.map (fun f => f x) ++
        (L.map (fun f => f x)).filter (fun v => decide (p v)))) := by
    intro L
    induction L with
    | nil =>
      intro P
      simpa using hF P
    | cons f L ih =>
      intro P
      have htrue := ih (P++[f])
      have hfalse := ih P
      have hite := FiniteAffineSimple.ite (hp f) htrue hfalse
      convert hite using 1
      funext x
      by_cases hx : p (f x) <;> simp [hx,List.map_append,List.append_assoc]
  simpa using haux L []

theorem weightBase_affineList_finiteAffineSimple {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineSimple (fun x => weightBase (L.map (fun f => f x))) := by
  have hquarter : FiniteAffineUnion {x : Fin m → ℝ |
      ∀ v ∈ L.map (fun f => f x), v < (1/4 : ℝ)} := by
    have hh := finiteAffineUnion_list_forall L
      (fun f => {x : Fin m → ℝ | f x < (1/4 : ℝ)})
      (fun f _ => finiteAffineUnion_lt f (AffineMap.const ℝ (Fin m → ℝ) (1/4)))
    simpa only [Set.mem_ofPred_eq,List.forall_mem_map] using hh
  unfold weightBase
  simp only [List.length_map]
  by_cases h0 : L.length = 0
  · simp only [if_pos h0]
    exact finiteAffineSimple_const 1
  · simp only [if_neg h0]
    by_cases h1 : L.length = 1
    · simp only [if_pos h1]
      exact finiteAffineSimple_const (-1)
    · simp only [if_neg h1]
      by_cases h2 : L.length = 2
      · simp only [if_pos h2]
        exact FiniteAffineSimple.ite hquarter
          (finiteAffineSimple_const (2/5)) (finiteAffineSimple_const 1)
      · simp only [if_neg h2]
        exact finiteAffineSimple_const (if L.length = 3 then -16/5 else 0)

theorem weightRaw_affineList_finiteAffineSimple {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineSimple (fun x => weightRaw (L.map (fun f => f x))) := by
  have hs : FiniteAffineSimple (fun x => (-1 : ℝ) ^
      ((L.map (fun f => f x)).filter (fun v => decide (v ≤ (1/8 : ℝ)))).length) := by
    apply finiteAffineSimple_filtered_formula (fun V => (-1 : ℝ)^V.length)
    · intro P
      simpa only [List.length_map] using
        finiteAffineSimple_const (E := Fin m → ℝ) ((-1 : ℝ)^P.length)
    · intro f
      exact finiteAffineUnion_le f (AffineMap.const ℝ (Fin m → ℝ) (1/8))
  have hl := finiteAffineSimple_filtered_formula weightBase
    weightBase_affineList_finiteAffineSimple (fun v : ℝ => (1/8 : ℝ) < v)
    (fun f => finiteAffineUnion_lt (AffineMap.const ℝ (Fin m → ℝ) (1/8)) f) L
  exact hs.mul hl

theorem explicitWeight_affineList_finiteAffineSimple {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineSimple (fun x => explicitWeight (L.map (fun f => f x))) :=
  FiniteAffineSimple.ite (weightG1_affineList_finiteAffineUnion L)
    (weightRaw_affineList_finiteAffineSimple L) (finiteAffineSimple_const 0)

theorem indexSubsetSum_affineList_finiteAffineSimple {m : ℕ}
    (L : List ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) :
    FiniteAffineSimple (fun x => indexSubsetSum (L.map (fun f => f x))) := by
  let terms : List ((Fin m → ℝ) → ℝ) := L.sublists.map
    (fun I x => explicitWeight (I.map (fun f => f x)))
  have hterms : ∀ f ∈ terms, FiniteAffineSimple f := by
    intro f hf
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hf
    exact explicitWeight_affineList_finiteAffineSimple I
  have hsum := finiteAffineSimple_list_sum terms hterms
  simpa only [indexSubsetSum,List.sublists_map,List.map_map,Function.comp_def,terms] using hsum

end GoldbachChowla
