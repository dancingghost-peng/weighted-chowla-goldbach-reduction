import GoldbachChowla.Analytic.AffineCellProjection
import Mathlib.LinearAlgebra.Pi

/-! Exact elimination of any finite tuple of real variables from an affine
cell. Equality constraints are retained, so lower-dimensional faces are not
discarded or replaced by their closure. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem affineCell_preimage_iff {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] (r : E →ᵃ[ℝ] H)
    (F G : Finset (H →ᵃ[ℝ] ℝ)) (x : E) :
    x ∈ affineCell (F.image (fun f => f.comp r)) (G.image (fun g => g.comp r)) ↔
      r x ∈ affineCell F G := by
  constructor
  · rintro ⟨hs,he⟩
    exact ⟨fun f hf => hs (f.comp r) (Finset.mem_image.mpr ⟨f,hf,rfl⟩),
      fun g hg => he (g.comp r) (Finset.mem_image.mpr ⟨g,hg,rfl⟩)⟩
  · rintro ⟨hs,he⟩
    constructor
    · intro f' hf'
      obtain ⟨f,hf,hff⟩ := Finset.mem_image.mp hf'
      subst f'
      exact hs f hf
    · intro g' hg'
      obtain ⟨g,hg,hgg⟩ := Finset.mem_image.mp hg'
      subst g'
      exact he g hg

def finTupleReassemble (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    (ℝ × ((Fin n → ℝ) × E)) ≃ₗ[ℝ] ((Fin (n+1) → ℝ) × E) :=
  (LinearEquiv.prodAssoc ℝ ℝ (Fin n → ℝ) E).symm.trans
    ((Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).prodCongr (LinearEquiv.refl ℝ E))

theorem finTupleReassemble_apply (n : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (v : Fin n → ℝ) (x : E) :
    finTupleReassemble n E (t,(v,x)) = (Fin.cons t v,x) := rfl

theorem affineCell_project_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (F G : Finset (((Fin n → ℝ) × E) →ᵃ[ℝ] ℝ)) :
    ∃ F' G' : Finset (E →ᵃ[ℝ] ℝ), ∀ x : E,
      (∃ v : Fin n → ℝ, (v,x) ∈ affineCell F G) ↔ x ∈ affineCell F' G' := by
  induction n with
  | zero =>
    let r : E →ₗ[ℝ] ((Fin 0 → ℝ) × E) :=
      (0 : E →ₗ[ℝ] (Fin 0 → ℝ)).prod (LinearMap.id : E →ₗ[ℝ] E)
    refine ⟨F.image (fun f => f.comp r.toAffineMap),
      G.image (fun g => g.comp r.toAffineMap),?_⟩
    intro x
    rw [affineCell_preimage_iff]
    constructor
    · rintro ⟨v,hv⟩
      have hz : v = 0 := Subsingleton.elim _ _
      change ((0 : Fin 0 → ℝ),x) ∈ affineCell F G
      simpa only [hz] using hv
    · intro hx
      change ((0 : Fin 0 → ℝ),x) ∈ affineCell F G at hx
      exact ⟨0,hx⟩
  | succ n ih =>
    let r := (finTupleReassemble n E).toAffineMap
    let Fs := F.image (fun f => f.comp r)
    let Gs := G.image (fun g => g.comp r)
    obtain ⟨Ft,Gt,ht⟩ := affineCell_project_first Fs Gs
    obtain ⟨F',G',hfinal⟩ := ih Ft Gt
    refine ⟨F',G',?_⟩
    intro x
    rw [← hfinal x]
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨Fin.tail v,(ht (Fin.tail v,x)).mp ?_⟩
      refine ⟨v 0,?_⟩
      change (v 0,(Fin.tail v,x)) ∈
        affineCell (F.image (fun f => f.comp r)) (G.image (fun g => g.comp r))
      rw [affineCell_preimage_iff]
      change (Fin.cons (v 0) (Fin.tail v),x) ∈ affineCell F G
      rwa [Fin.cons_self_tail]
    · rintro ⟨v,hv⟩
      obtain ⟨t,htv⟩ := (ht (v,x)).mpr hv
      refine ⟨Fin.cons t v,?_⟩
      have hh := (affineCell_preimage_iff r F G (t,(v,x))).mp htv
      exact hh

end GoldbachChowla
