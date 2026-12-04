import GoldbachChowla.Analytic.FiniteAffineProjection
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! Finite unions of exact affine cells, closed under the finite operations
and projections used by the actual atom and coagulation domains. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

def FiniteAffineUnion {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ n : ℕ, ∃ F G : Fin n → Finset (E →ᵃ[ℝ] ℝ),
    ∀ x : E, x ∈ S ↔ ∃ i : Fin n, x ∈ affineCell (F i) (G i)

theorem finiteAffineUnion_family {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite ι] (F G : ι → Finset (E →ᵃ[ℝ] ℝ)) :
    FiniteAffineUnion {x : E | ∃ i : ι, x ∈ affineCell (F i) (G i)} := by
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,fun j => F (e.symm j),fun j => G (e.symm j),?_⟩
  intro x
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,by simpa only [Equiv.symm_apply_apply] using hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨e.symm j,hj⟩

theorem finiteAffineUnion_cell {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : Finset (E →ᵃ[ℝ] ℝ)) : FiniteAffineUnion (affineCell F G) := by
  refine ⟨1,fun _ => F,fun _ => G,?_⟩
  intro x
  exact ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩

theorem finiteAffineUnion_univ {E : Type*} [AddCommGroup E] [Module ℝ E] :
    FiniteAffineUnion (Set.univ : Set E) := by
  have hh := finiteAffineUnion_cell (∅ : Finset (E →ᵃ[ℝ] ℝ)) ∅
  simpa only [affineCell,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,
    and_self,Set.setOf_true] using hh

theorem affineCell_union_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G H K : Finset (E →ᵃ[ℝ] ℝ)) (x : E) :
    x ∈ affineCell (F∪H) (G∪K) ↔ x ∈ affineCell F G ∧ x ∈ affineCell H K := by
  constructor
  · rintro ⟨hs,he⟩
    exact ⟨⟨fun f hf => hs f (Finset.mem_union_left _ hf),
        fun g hg => he g (Finset.mem_union_left _ hg)⟩,
      ⟨fun f hf => hs f (Finset.mem_union_right _ hf),
        fun g hg => he g (Finset.mem_union_right _ hg)⟩⟩
  · rintro ⟨⟨hs,he⟩,⟨ht,hk⟩⟩
    constructor
    · intro f hf
      exact (Finset.mem_union.mp hf).elim (hs f) (ht f)
    · intro g hg
      exact (Finset.mem_union.mp hg).elim (he g) (hk g)

theorem FiniteAffineUnion.inter {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (hS : FiniteAffineUnion S) (hT : FiniteAffineUnion T) :
    FiniteAffineUnion (S∩T) := by
  obtain ⟨n,F,G,hs⟩ := hS
  obtain ⟨m,H,K,ht⟩ := hT
  have hh := finiteAffineUnion_family
    (fun p : Fin n × Fin m => F p.1 ∪ H p.2)
    (fun p : Fin n × Fin m => G p.1 ∪ K p.2)
  have heq : {x : E | ∃ p : Fin n × Fin m,
      x ∈ affineCell (F p.1∪H p.2) (G p.1∪K p.2)} = S∩T := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,hij⟩
      obtain ⟨hi,hj⟩ := (affineCell_union_iff _ _ _ _ x).mp hij
      exact ⟨(hs x).mpr ⟨i,hi⟩,(ht x).mpr ⟨j,hj⟩⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨i,hi⟩ := (hs x).mp hx
      obtain ⟨j,hj⟩ := (ht x).mp hy
      exact ⟨(i,j),(affineCell_union_iff _ _ _ _ x).mpr ⟨hi,hj⟩⟩
  rwa [heq] at hh

theorem FiniteAffineUnion.union {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (hS : FiniteAffineUnion S) (hT : FiniteAffineUnion T) :
    FiniteAffineUnion (S∪T) := by
  obtain ⟨n,F,G,hs⟩ := hS
  obtain ⟨m,H,K,ht⟩ := hT
  have hh := finiteAffineUnion_family (Sum.elim F H) (Sum.elim G K)
  have heq : {x : E | ∃ i : Fin n ⊕ Fin m,
      x ∈ affineCell (Sum.elim F H i) (Sum.elim G K i)} = S∪T := by
    ext x
    constructor
    · rintro ⟨i,hi⟩
      cases i with
      | inl i => exact Or.inl ((hs x).mpr ⟨i,hi⟩)
      | inr j => exact Or.inr ((ht x).mpr ⟨j,hi⟩)
    · rintro (hx | hy)
      · obtain ⟨i,hi⟩ := (hs x).mp hx
        exact ⟨Sum.inl i,hi⟩
      · obtain ⟨j,hj⟩ := (ht x).mp hy
        exact ⟨Sum.inr j,hj⟩
  rwa [heq] at hh

theorem finiteAffineUnion_finset_forall {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (S : ι → Set E) (hS : ∀ i ∈ s, FiniteAffineUnion (S i)) :
    FiniteAffineUnion {x : E | ∀ i ∈ s, x ∈ S i} := by
  induction s using Finset.induction_on with
  | empty => simpa using (finiteAffineUnion_univ : FiniteAffineUnion (Set.univ : Set E))
  | @insert a s ha ih =>
    have ht := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    have hh := (hS a (Finset.mem_insert_self a s)).inter ht
    have heq : S a ∩ {x : E | ∀ i ∈ s, x ∈ S i} =
        {x : E | ∀ i ∈ insert a s, x ∈ S i} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Finset.mem_insert,
        forall_eq_or_imp]
    rwa [heq] at hh

theorem finiteAffineUnion_list_forall {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (L : List ι) (S : ι → Set E) (hS : ∀ i ∈ L, FiniteAffineUnion (S i)) :
    FiniteAffineUnion {x : E | ∀ i ∈ L, x ∈ S i} := by
  have hh := finiteAffineUnion_finset_forall L.toFinset S (by simpa using hS)
  simpa only [List.mem_toFinset] using hh

theorem FiniteAffineUnion.preimage {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] {S : Set H} (hS : FiniteAffineUnion S)
    (r : E →ᵃ[ℝ] H) : FiniteAffineUnion (r ⁻¹' S) := by
  obtain ⟨n,F,G,hs⟩ := hS
  refine ⟨n,fun i => (F i).image (fun f => f.comp r),
    fun i => (G i).image (fun g => g.comp r),?_⟩
  intro x
  rw [Set.mem_preimage,hs]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(affineCell_preimage_iff r _ _ x).mpr hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,(affineCell_preimage_iff r _ _ x).mp hi⟩

theorem FiniteAffineUnion.project {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) {S : Set ((Fin n → ℝ) × E)} (hS : FiniteAffineUnion S) :
    FiniteAffineUnion {x : E | ∃ v : Fin n → ℝ, (v,x) ∈ S} := by
  obtain ⟨m,F,G,hs⟩ := hS
  let result := fun i : Fin m => affineCell_project_finite n (F i) (G i)
  let F' := fun i : Fin m => (result i).choose
  let G' := fun i : Fin m => (result i).choose_spec.choose
  have hcell (i : Fin m) := (result i).choose_spec.choose_spec
  refine ⟨m,F',G',?_⟩
  intro x
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨i,hi⟩ := (hs (v,x)).mp hv
    exact ⟨i,(hcell i x).mp ⟨v,hi⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨v,hv⟩ := (hcell i x).mpr hi
    exact ⟨v,(hs (v,x)).mpr ⟨i,hv⟩⟩

end GoldbachChowla
