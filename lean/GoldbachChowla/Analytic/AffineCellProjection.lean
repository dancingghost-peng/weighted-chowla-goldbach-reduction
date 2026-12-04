import GoldbachChowla.Analytic.StrictLinearElimination

/-! Finite affine cells allow strict inequalities and exact equalities.
Projection either solves one nonconstant equality or applies strict
Fourier--Motzkin elimination while retaining the parameter-only equalities.
Thus no closure or boundary approximation is made at this step. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

def affineCell {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : Finset (E →ᵃ[ℝ] ℝ)) : Set E :=
  {x | (∀ f ∈ F, 0 < f x) ∧ ∀ g ∈ G, g x = 0}

theorem affineCell_project_first {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F G : Finset ((ℝ × E) →ᵃ[ℝ] ℝ)) :
    ∃ F' G' : Finset (E →ᵃ[ℝ] ℝ), ∀ x : E,
      (∃ t : ℝ, (t,x) ∈ affineCell F G) ↔ x ∈ affineCell F' G' := by
  by_cases hex : ∃ g ∈ G, g.linear (1,0) ≠ 0
  · obtain ⟨g,hg,hg0⟩ := hex
    let base := g.comp (LinearMap.inr ℝ ℝ E).toAffineMap
    let tmap : E →ᵃ[ℝ] ℝ := (-(g.linear (1,0))⁻¹) • base
    let r : E →ᵃ[ℝ] (ℝ × E) := tmap.prod (AffineMap.id ℝ E)
    refine ⟨F.image (fun f => f.comp r),G.image (fun h => h.comp r),?_⟩
    intro x
    have hsolve (t : ℝ) (ht : g (t,x) = 0) : t = tmap x := by
      have hd := affine_product_first_coordinate g t x
      have hm : t*g.linear (1,0) = -g (0,x) := by nlinarith only [hd,ht]
      have hh : t = -g (0,x)/g.linear (1,0) := (eq_div_iff hg0).mpr hm
      change t = (-(g.linear (1,0))⁻¹)*g (0,x)
      simpa only [div_eq_mul_inv,neg_mul,mul_neg,mul_comm] using hh
    constructor
    · rintro ⟨t,hs,he⟩
      have ht := hsolve t (he g hg)
      constructor
      · intro f' hf'
        obtain ⟨f,hf,hff⟩ := Finset.mem_image.mp hf'
        subst f'
        change 0 < f (tmap x,x)
        rw [← ht]
        exact hs f hf
      · intro h' hh'
        obtain ⟨h,hh,hhh⟩ := Finset.mem_image.mp hh'
        subst h'
        change h (tmap x,x) = 0
        rw [← ht]
        exact he h hh
    · rintro ⟨hs,he⟩
      refine ⟨tmap x,?_,?_⟩
      · intro f hf
        exact hs (f.comp r) (Finset.mem_image.mpr ⟨f,hf,rfl⟩)
      · intro h hh
        exact he (h.comp r) (Finset.mem_image.mpr ⟨h,hh,rfl⟩)
  · have hzero : ∀ g ∈ G, g.linear (1,0) = 0 := by
      intro g hg
      by_contra hn
      exact hex ⟨g,hg,hn⟩
    obtain ⟨F',hF'⟩ := strictAffineRegion_project_first F
    let b := fun g : (ℝ × E) →ᵃ[ℝ] ℝ =>
      g.comp (LinearMap.inr ℝ ℝ E).toAffineMap
    refine ⟨F',G.image b,?_⟩
    intro x
    have hparam (g : (ℝ × E) →ᵃ[ℝ] ℝ) (hg : g ∈ G) (t : ℝ) :
        g (t,x) = b g x := by
      change g (t,x) = g (0,x)
      have hh := affine_product_first_coordinate g t x
      simpa only [hzero g hg,mul_zero,zero_add] using hh
    constructor
    · rintro ⟨t,hs,he⟩
      refine ⟨(hF' x).mp ⟨t,hs⟩,?_⟩
      intro h hh
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hh
      rw [← hparam g hg t]
      exact he g hg
    · rintro ⟨hs,he⟩
      obtain ⟨t,ht⟩ := (hF' x).mpr hs
      refine ⟨t,ht,?_⟩
      intro g hg
      rw [hparam g hg t]
      exact he (b g) (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

end GoldbachChowla
