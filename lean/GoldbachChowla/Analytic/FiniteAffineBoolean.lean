import GoldbachChowla.Analytic.CoagulationFiniteAffine

/-! Boolean closure of exact finite affine cells.  Weak inequalities and
equality faces are retained when a strict constraint is complemented. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem finiteAffineUnion_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E →ᵃ[ℝ] ℝ) : FiniteAffineUnion {x : E | f x ≤ g x} := by
  have hh := (finiteAffineUnion_lt f g).union (finiteAffineUnion_eq f g)
  have heq : {x : E | f x < g x} ∪ {x : E | f x = g x} =
      {x : E | f x ≤ g x} := by
    ext x
    change f x < g x ∨ f x = g x ↔ f x ≤ g x
    exact ⟨fun h => h.elim le_of_lt Eq.le,lt_or_eq_of_le⟩
  rwa [heq] at hh

theorem finiteAffineUnion_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) : FiniteAffineUnion {x : E | f x ≠ 0} := by
  have hh := (finiteAffineUnion_pos (-f)).union (finiteAffineUnion_pos f)
  have heq : {x : E | 0 < (-f) x} ∪ {x : E | 0 < f x} =
      {x : E | f x ≠ 0} := by
    ext x
    change 0 < -(f x) ∨ 0 < f x ↔ f x ≠ 0
    rw [neg_pos]
    exact ne_iff_lt_or_gt.symm
  rwa [heq] at hh

theorem affineCell_compl_finiteAffineUnion {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : Finset (E →ᵃ[ℝ] ℝ)) : FiniteAffineUnion (affineCell F G)ᶜ := by
  let C : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 0
  have hF := FiniteAffineUnion.finite_iUnion
    (fun f : {f // f ∈ F} => {x : E | f.val x ≤ 0})
    (fun f => finiteAffineUnion_le f.val C)
  have hG := FiniteAffineUnion.finite_iUnion
    (fun g : {g // g ∈ G} => {x : E | g.val x ≠ 0})
    (fun g => finiteAffineUnion_ne_zero g.val)
  have hh := hF.union hG
  have heq : (⋃ f : {f // f ∈ F}, {x : E | f.val x ≤ 0}) ∪
      (⋃ g : {g // g ∈ G}, {x : E | g.val x ≠ 0}) = (affineCell F G)ᶜ := by
    ext x
    simp only [Set.mem_union,Set.mem_iUnion,Set.mem_ofPred_eq,Set.mem_compl_iff,affineCell]
    constructor
    · rintro (⟨f,hf⟩ | ⟨g,hg⟩) ⟨hpos,hzero⟩
      · exact (not_lt_of_ge hf) (hpos f.val f.property)
      · exact hg (hzero g.val g.property)
    · intro h
      by_cases hf : ∀ f ∈ F, 0 < f x
      · right
        have hg : ¬ ∀ g ∈ G, g x = 0 := fun hg => h ⟨hf,hg⟩
        push Not at hg
        obtain ⟨g,hg,hgx⟩ := hg
        exact ⟨⟨g,hg⟩,hgx⟩
      · left
        push Not at hf
        obtain ⟨f,hf,hfx⟩ := hf
        exact ⟨⟨f,hf⟩,hfx⟩
  rwa [heq] at hh

theorem FiniteAffineUnion.compl {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : FiniteAffineUnion S) : FiniteAffineUnion Sᶜ := by
  obtain ⟨n,F,G,hs⟩ := hS
  have hh := finiteAffineUnion_finset_forall (Finset.univ : Finset (Fin n))
    (fun i => (affineCell (F i) (G i))ᶜ)
    (fun i _ => affineCell_compl_finiteAffineUnion (F i) (G i))
  have heq : {x : E | ∀ i ∈ (Finset.univ : Finset (Fin n)),
      x ∈ (affineCell (F i) (G i))ᶜ} = Sᶜ := by
    ext x
    simp only [Finset.mem_univ,forall_const,Set.mem_ofPred_eq,Set.mem_compl_iff,hs]
    exact not_exists.symm
  rwa [heq] at hh

theorem FiniteAffineUnion.diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Set E} (hS : FiniteAffineUnion S) (hT : FiniteAffineUnion T) :
    FiniteAffineUnion (S \ T) := hS.inter hT.compl

end GoldbachChowla
