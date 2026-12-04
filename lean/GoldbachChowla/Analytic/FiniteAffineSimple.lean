import GoldbachChowla.Analytic.FiniteAffineBoolean

/-! Finite-valued functions whose exact level sets are finite unions of
affine cells.  Closure is proved for arbitrary scalar operations and
piecewise choices, so all actual filter masks can be retained. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem finiteAffineUnion_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    FiniteAffineUnion (∅ : Set E) := by
  refine ⟨0,Fin.elim0,Fin.elim0,?_⟩
  intro x
  exact ⟨fun h => False.elim h,fun ⟨i,_⟩ => Fin.elim0 i⟩

def FiniteAffineSimple {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  (Set.range f).Finite ∧ ∀ c : ℝ, FiniteAffineUnion {x : E | f x = c}

theorem finiteAffineSimple_const {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) :
    FiniteAffineSimple (fun _ : E => a) := by
  refine ⟨Set.finite_range_const,?_⟩
  intro c
  by_cases hc : a = c
  · simpa only [hc,Set.setOf_true] using
      (finiteAffineUnion_univ : FiniteAffineUnion (Set.univ : Set E))
  · simpa only [hc,Set.setOf_false] using
      (finiteAffineUnion_empty : FiniteAffineUnion (∅ : Set E))

theorem FiniteAffineSimple.map₂ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : E → ℝ} (hf : FiniteAffineSimple f) (hg : FiniteAffineSimple g)
    (op : ℝ → ℝ → ℝ) : FiniteAffineSimple (fun x => op (f x) (g x)) := by
  let A := {a : ℝ // a ∈ Set.range f}
  let B := {b : ℝ // b ∈ Set.range g}
  haveI : Finite A := hf.1.to_subtype
  haveI : Finite B := hg.1.to_subtype
  constructor
  · apply (Set.finite_range (fun p : A × B => op p.1.val p.2.val)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨(⟨f x,⟨x,rfl⟩⟩,⟨g x,⟨x,rfl⟩⟩),rfl⟩
  · intro c
    let I := {p : A × B // op p.1.val p.2.val = c}
    have hh := FiniteAffineUnion.finite_iUnion
      (fun p : I => {x : E | f x = p.val.1.val} ∩ {x : E | g x = p.val.2.val})
      (fun p => (hf.2 p.val.1.val).inter (hg.2 p.val.2.val))
    have heq : (⋃ p : I,
        {x : E | f x = p.val.1.val} ∩ {x : E | g x = p.val.2.val}) =
        {x : E | op (f x) (g x) = c} := by
      ext x
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p,hf,hg⟩
        rw [hf,hg]
        exact p.property
      · intro hx
        exact ⟨⟨(⟨f x,⟨x,rfl⟩⟩,⟨g x,⟨x,rfl⟩⟩),hx⟩,rfl,rfl⟩
    rwa [heq] at hh

theorem FiniteAffineSimple.add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : E → ℝ} (hf : FiniteAffineSimple f) (hg : FiniteAffineSimple g) :
    FiniteAffineSimple (fun x => f x+g x) := hf.map₂ hg (·+·)

theorem FiniteAffineSimple.mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : E → ℝ} (hf : FiniteAffineSimple f) (hg : FiniteAffineSimple g) :
    FiniteAffineSimple (fun x => f x*g x) := hf.map₂ hg (·*·)

theorem FiniteAffineSimple.ite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : E → ℝ} {P : E → Prop} [DecidablePred P]
    (hP : FiniteAffineUnion {x : E | P x})
    (hf : FiniteAffineSimple f) (hg : FiniteAffineSimple g) :
    FiniteAffineSimple (fun x => if P x then f x else g x) := by
  refine ⟨Set.finite_range_ite hf.1 hg.1,?_⟩
  intro c
  have hh := (hP.inter (hf.2 c)).union (hP.compl.inter (hg.2 c))
  have heq : ({x : E | P x} ∩ {x : E | f x = c}) ∪
      (({x : E | P x})ᶜ ∩ {x : E | g x = c}) =
      {x : E | (if P x then f x else g x) = c} := by
    ext x
    by_cases hx : P x <;> simp [hx]
  rwa [heq] at hh

theorem finiteAffineSimple_list_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : List (E → ℝ)) (hL : ∀ f ∈ L, FiniteAffineSimple f) :
    FiniteAffineSimple (fun x => (L.map (fun f => f x)).sum) := by
  induction L with
  | nil => simpa only [List.map_nil,List.sum_nil] using finiteAffineSimple_const (E := E) 0
  | cons f L ih =>
    have ht := ih (fun g hg => hL g (List.mem_cons_of_mem f hg))
    simpa only [List.map_cons,List.sum_cons] using (hL f (by simp)).add ht

end GoldbachChowla
