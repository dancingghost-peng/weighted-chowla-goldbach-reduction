import GoldbachChowla.Analytic.FiniteAffineBoolean
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The boundary of an exact finite affine union is covered by finitely
many proper affine hyperplanes.  Constant constraints are removed before
forming the cover, so the zero affine function cannot trivialize it. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Set

namespace GoldbachChowla

def FiniteAffineBoundary {m : ℕ} (S : Set (Fin m → ℝ)) : Prop :=
  ∃ F : Finset ((Fin m → ℝ) →ᵃ[ℝ] ℝ), (∀ f ∈ F, f.linear ≠ 0) ∧
    ∀ x ∈ frontier S, ∃ f ∈ F, f x = 0

theorem finiteAffineBoundary_empty (m : ℕ) :
    FiniteAffineBoundary (∅ : Set (Fin m → ℝ)) := by
  refine ⟨∅,by simp,?_⟩
  simp

theorem finiteAffineBoundary_univ (m : ℕ) :
    FiniteAffineBoundary (univ : Set (Fin m → ℝ)) := by
  refine ⟨∅,by simp,?_⟩
  simp

theorem FiniteAffineBoundary.compl {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : FiniteAffineBoundary S) : FiniteAffineBoundary Sᶜ := by
  simpa only [FiniteAffineBoundary,frontier_compl] using hS

theorem FiniteAffineBoundary.union {m : ℕ} {S T : Set (Fin m → ℝ)}
    (hS : FiniteAffineBoundary S) (hT : FiniteAffineBoundary T) :
    FiniteAffineBoundary (S∪T) := by
  obtain ⟨F,hF,hS⟩ := hS
  obtain ⟨G,hG,hT⟩ := hT
  refine ⟨F∪G,?_,?_⟩
  · intro f hf
    exact (Finset.mem_union.mp hf).elim (hF f) (hG f)
  · intro x hx
    rcases frontier_union_subset S T hx with hx | hx
    · obtain ⟨f,hf,hfx⟩ := hS x hx.1
      exact ⟨f,Finset.mem_union_left G hf,hfx⟩
    · obtain ⟨f,hf,hfx⟩ := hT x hx.2
      exact ⟨f,Finset.mem_union_right F hf,hfx⟩

theorem FiniteAffineBoundary.inter {m : ℕ} {S T : Set (Fin m → ℝ)}
    (hS : FiniteAffineBoundary S) (hT : FiniteAffineBoundary T) :
    FiniteAffineBoundary (S∩T) := by
  simpa only [compl_union,compl_compl] using (hS.compl.union hT.compl).compl

theorem finiteAffineBoundary_finset_forall {m : ℕ} {ι : Type*}
    (s : Finset ι) (S : ι → Set (Fin m → ℝ))
    (hS : ∀ i ∈ s, FiniteAffineBoundary (S i)) :
    FiniteAffineBoundary {x : Fin m → ℝ | ∀ i ∈ s, x ∈ S i} := by
  induction s using Finset.induction_on with
  | empty => simpa using finiteAffineBoundary_univ m
  | @insert a s ha ih =>
    have hh := (hS a (Finset.mem_insert_self a s)).inter
      (ih (fun i hi => hS i (Finset.mem_insert_of_mem hi)))
    have heq : S a ∩ {x : Fin m → ℝ | ∀ i ∈ s, x ∈ S i} =
        {x : Fin m → ℝ | ∀ i ∈ insert a s, x ∈ S i} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Finset.mem_insert,forall_eq_or_imp]
    rwa [heq] at hh

theorem finiteAffineBoundary_pos {m : ℕ} (f : (Fin m → ℝ) →ᵃ[ℝ] ℝ) :
    FiniteAffineBoundary {x : Fin m → ℝ | 0 < f x} := by
  by_cases hf : f.linear = 0
  · obtain ⟨c,rfl⟩ := f.linear_eq_zero_iff_exists_const.mp hf
    by_cases hc : 0 < c
    · simpa only [AffineMap.const_apply,hc,Set.ofPred_true] using finiteAffineBoundary_univ m
    · simpa only [AffineMap.const_apply,hc,Set.ofPred_false] using finiteAffineBoundary_empty m
  · refine ⟨{f},by simpa only [Finset.mem_singleton,forall_eq] using hf,?_⟩
    intro x hx
    have hfx := frontier_lt_subset_eq continuous_const f.continuous_of_finiteDimensional hx
    exact ⟨f,Finset.mem_singleton_self f,hfx.symm⟩

theorem finiteAffineBoundary_zero {m : ℕ} (f : (Fin m → ℝ) →ᵃ[ℝ] ℝ) :
    FiniteAffineBoundary {x : Fin m → ℝ | f x = 0} := by
  by_cases hf : f.linear = 0
  · obtain ⟨c,rfl⟩ := f.linear_eq_zero_iff_exists_const.mp hf
    by_cases hc : c = 0
    · simpa only [AffineMap.const_apply,hc,Set.ofPred_true] using finiteAffineBoundary_univ m
    · simpa only [AffineMap.const_apply,hc,Set.ofPred_false] using finiteAffineBoundary_empty m
  · refine ⟨{f},by simpa only [Finset.mem_singleton,forall_eq] using hf,?_⟩
    intro x hx
    have hclosed : IsClosed {x : Fin m → ℝ | f x = 0} :=
      isClosed_eq f.continuous_of_finiteDimensional continuous_const
    exact ⟨f,Finset.mem_singleton_self f,hclosed.frontier_subset hx⟩

theorem affineCell_finiteAffineBoundary {m : ℕ}
    (F G : Finset ((Fin m → ℝ) →ᵃ[ℝ] ℝ)) : FiniteAffineBoundary (affineCell F G) := by
  have hF := finiteAffineBoundary_finset_forall F
    (fun f => {x : Fin m → ℝ | 0 < f x}) (fun f _ => finiteAffineBoundary_pos f)
  have hG := finiteAffineBoundary_finset_forall G
    (fun g => {x : Fin m → ℝ | g x = 0}) (fun g _ => finiteAffineBoundary_zero g)
  simpa only [affineCell,Set.inter_def,Set.mem_ofPred_eq] using hF.inter hG

theorem FiniteAffineUnion.finiteAffineBoundary {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : FiniteAffineUnion S) : FiniteAffineBoundary S := by
  obtain ⟨n,F,G,hs⟩ := hS
  have hh := finiteAffineBoundary_finset_forall (Finset.univ : Finset (Fin n))
    (fun i => (affineCell (F i) (G i))ᶜ)
    (fun i _ => (affineCell_finiteAffineBoundary (F i) (G i)).compl)
  have heq : {x : Fin m → ℝ | ∀ i ∈ (Finset.univ : Finset (Fin n)),
      x ∈ (affineCell (F i) (G i))ᶜ} = Sᶜ := by
    ext x
    simp only [Finset.mem_univ,forall_const,Set.mem_ofPred_eq,Set.mem_compl_iff,hs]
    exact not_exists.symm
  rw [heq] at hh
  simpa only [compl_compl] using hh.compl

end GoldbachChowla
