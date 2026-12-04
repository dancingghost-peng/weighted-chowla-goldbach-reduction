import GoldbachChowla.Analytic.AtomFiniteAffine
import Mathlib.Data.Fintype.Sigma

/-! Exact finite affine geometry of the actual coagulation domain.  The
existential atom variables are eliminated, rather than replaced by an
assumed polyhedral partition. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem FiniteAffineUnion.finite_iUnion {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite ι] (S : ι → Set E) (hS : ∀ i, FiniteAffineUnion (S i)) :
    FiniteAffineUnion (⋃ i, S i) := by
  choose n F G h using hS
  have hh := finiteAffineUnion_family
    (fun p : Σ i, Fin (n i) => F p.1 p.2)
    (fun p : Σ i, Fin (n i) => G p.1 p.2)
  have heq : {x : E | ∃ p : Σ i, Fin (n i), x ∈ affineCell (F p.1 p.2) (G p.1 p.2)} =
      ⋃ i, S i := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i,j⟩,hj⟩
      exact ⟨i,(h i x).mpr ⟨j,hj⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := (h i x).mp hi
      exact ⟨⟨i,j⟩,hj⟩
  rwa [heq] at hh

theorem FiniteAffineUnion.affine_image {m k : ℕ} {S : Set (Fin m → ℝ)}
    (hS : FiniteAffineUnion S) (r : (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ)) :
    FiniteAffineUnion (r '' S) := by
  let fst : ((Fin m → ℝ) × (Fin k → ℝ)) →ᵃ[ℝ] (Fin m → ℝ) :=
    (LinearMap.fst ℝ (Fin m → ℝ) (Fin k → ℝ)).toAffineMap
  let snd : ((Fin m → ℝ) × (Fin k → ℝ)) →ᵃ[ℝ] (Fin k → ℝ) :=
    (LinearMap.snd ℝ (Fin m → ℝ) (Fin k → ℝ)).toAffineMap
  have hgraph : FiniteAffineUnion {p : (Fin m → ℝ) × (Fin k → ℝ) |
      ∀ i : Fin k, r p.1 i = p.2 i} := by
    have hh := finiteAffineUnion_finset_forall (Finset.univ : Finset (Fin k))
      (fun i => {p : (Fin m → ℝ) × (Fin k → ℝ) | r p.1 i = p.2 i})
      (fun i _ => finiteAffineUnion_eq
        ((AffineMap.proj i).comp (r.comp fst)) ((AffineMap.proj i).comp snd))
    simpa only [Finset.mem_univ,forall_const,Set.mem_setOf_eq] using hh
  have hp := ((hS.preimage fst).inter hgraph).project m
  have heq : {y : Fin k → ℝ | ∃ v : Fin m → ℝ,
      (v,y) ∈ (fst ⁻¹' S) ∩ {p : (Fin m → ℝ) × (Fin k → ℝ) |
        ∀ i : Fin k, r p.1 i = p.2 i}} = r '' S := by
    ext y
    constructor
    · rintro ⟨v,hv,hvy⟩
      exact ⟨v,hv,funext hvy⟩
    · rintro ⟨v,hv,hvy⟩
      exact ⟨v,hv,fun i => congrFun hvy i⟩
  rwa [heq] at hp

def coagulationAffine (k : ℕ) {m : ℕ} (S : List (List (Fin m))) :
    (Fin m → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
  AffineMap.pi (fun i : Fin k => indexSumAffine (S.getD i []))

theorem coagulationAffine_apply (k : ℕ) {m : ℕ} (S : List (List (Fin m)))
    (x : Fin m → ℝ) : coagulationAffine k S x = coagulationMap k S x := by
  funext i
  exact indexSumAffine_apply (S.getD i []) x

theorem coagulationCoordinateDomain_finiteAffineUnion (k : ℕ) :
    FiniteAffineUnion {y : Fin k → ℝ | CoagulationRegion (List.ofFn y)} := by
  rw [coagulation_coordinate_eq_finite_union]
  apply FiniteAffineUnion.finite_iUnion
  intro shape
  have hh := (atomCoordinateDomain_finiteAffineUnion shape.1.val).affine_image
    (coagulationAffine k shape.2.val)
  simpa only [coagulationAffine_apply] using hh

end GoldbachChowla
