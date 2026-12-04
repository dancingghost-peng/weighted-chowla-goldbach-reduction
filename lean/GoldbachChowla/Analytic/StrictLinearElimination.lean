import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith

/-! One-variable strict Fourier--Motzkin elimination. The finite lower and
upper constraints are separated explicitly, including the one-sided and
empty cases. Applied to affine right sides, projection retains finitely
many strict affine inequalities. -/
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace GoldbachChowla

theorem exists_strict_between_finsets (L U : Finset ℝ)
    (hsep : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ t : ℝ, (∀ l ∈ L, l < t) ∧ (∀ u ∈ U, t < u) := by
  by_cases hL : L.Nonempty
  · by_cases hU : U.Nonempty
    · have hlt := hsep (L.max' hL) (L.max'_mem hL) (U.min' hU) (U.min'_mem hU)
      refine ⟨(L.max' hL+U.min' hU)/2,?_,?_⟩
      · intro l hl
        have hh := L.le_max' l hl
        linarith
      · intro u hu
        have hh := U.min'_le u hu
        linarith
    · refine ⟨L.max' hL+1,?_,?_⟩
      · intro l hl
        have hh := L.le_max' l hl
        linarith
      · intro u hu
        exact (hU ⟨u,hu⟩).elim
  · by_cases hU : U.Nonempty
    · refine ⟨U.min' hU-1,?_,?_⟩
      · intro l hl
        exact (hL ⟨l,hl⟩).elim
      · intro u hu
        have hh := U.min'_le u hu
        linarith
    · exact ⟨0,fun l hl => (hL ⟨l,hl⟩).elim,fun u hu => (hU ⟨u,hu⟩).elim⟩

theorem exists_strict_linear_parameter {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) :
    (∃ t : ℝ, ∀ i ∈ s, a i*t < b i) ↔
      (∀ i ∈ s, a i = 0 → 0 < b i) ∧
      (∀ l ∈ s, ∀ u ∈ s, a l < 0 → 0 < a u → b l/a l < b u/a u) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨?_,?_⟩
    · intro i hi hz
      simpa only [hz,zero_mul] using ht i hi
    · intro l hl u hu hneg hpos
      have hlow : b l/a l < t := (div_lt_iff_of_neg hneg).mpr (by simpa only [mul_comm] using ht l hl)
      have hupp : t < b u/a u := (lt_div_iff₀ hpos).mpr (by simpa only [mul_comm] using ht u hu)
      exact hlow.trans hupp
  · rintro ⟨hzero,hpairs⟩
    let L := (s.filter (fun i => a i < 0)).image (fun i => b i/a i)
    let U := (s.filter (fun i => 0 < a i)).image (fun i => b i/a i)
    have hsep : ∀ l ∈ L, ∀ u ∈ U, l < u := by
      intro l hl u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
      exact hpairs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    obtain ⟨t,hL,hU⟩ := exists_strict_between_finsets L U hsep
    refine ⟨t,?_⟩
    intro i hi
    rcases lt_trichotomy (a i) 0 with hneg | hz | hpos
    · have hh := hL (b i/a i) (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨hi,hneg⟩,rfl⟩)
      simpa only [mul_comm] using (div_lt_iff_of_neg hneg).mp hh
    · simpa only [hz,zero_mul] using hzero i hi hz
    · have hh := hU (b i/a i) (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨hi,hpos⟩,rfl⟩)
      simpa only [mul_comm] using (lt_div_iff₀ hpos).mp hh

def strictAffineRegion {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Finset (E →ᵃ[ℝ] ℝ)) : Set E := {x | ∀ f ∈ F, 0 < f x}

theorem strict_affine_projection {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (a : ι → ℝ) (b : ι → E →ᵃ[ℝ] ℝ) :
    ∃ F : Finset (E →ᵃ[ℝ] ℝ), ∀ x : E,
      (∃ t : ℝ, ∀ i ∈ s, a i*t < b i x) ↔ x ∈ strictAffineRegion F := by
  let Z := (s.filter (fun i => a i = 0)).image b
  let P := (s.filter (fun i => a i < 0)) ×ˢ (s.filter (fun i => 0 < a i))
  let g := fun p : ι × ι => (a p.2)⁻¹ • b p.2 - (a p.1)⁻¹ • b p.1
  refine ⟨Z ∪ P.image g,?_⟩
  intro x
  rw [exists_strict_linear_parameter]
  constructor
  · rintro ⟨hz,hp⟩ f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      exact hz i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    · obtain ⟨⟨l,u⟩,hlu,rfl⟩ := Finset.mem_image.mp hf
      have hl := Finset.mem_filter.mp (Finset.mem_product.mp hlu).1
      have hu := Finset.mem_filter.mp (Finset.mem_product.mp hlu).2
      have hh := hp l hl.1 u hu.1 hl.2 hu.2
      change 0 < (a u)⁻¹*b u x - (a l)⁻¹*b l x
      simpa only [div_eq_mul_inv,sub_pos,mul_comm] using hh
  · intro hF
    refine ⟨?_,?_⟩
    · intro i hi hz
      exact hF (b i) (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨hi,hz⟩,rfl⟩))
    · intro l hl u hu hn hp
      have hh := hF (g (l,u)) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(l,u),Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hl,hn⟩,Finset.mem_filter.mpr ⟨hu,hp⟩⟩,rfl⟩))
      change 0 < (a u)⁻¹*b u x - (a l)⁻¹*b l x at hh
      simpa only [div_eq_mul_inv,sub_pos,mul_comm] using hh

theorem affine_product_first_coordinate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (ℝ × E) →ᵃ[ℝ] ℝ) (t : ℝ) (x : E) :
    f (t,x) = t*f.linear (1,0)+f (0,x) := by
  have hv := f.map_vadd ((0 : ℝ),x) (t • ((1 : ℝ),(0 : E)))
  rw [f.linear.map_smul] at hv
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,smul_zero,vadd_eq_add,
    Prod.mk_add_mk,add_zero,zero_add] using hv

theorem strictAffineRegion_project_first {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Finset ((ℝ × E) →ᵃ[ℝ] ℝ)) :
    ∃ G : Finset (E →ᵃ[ℝ] ℝ), ∀ x : E,
      (∃ t : ℝ, (t,x) ∈ strictAffineRegion F) ↔ x ∈ strictAffineRegion G := by
  let a := fun f : (ℝ × E) →ᵃ[ℝ] ℝ => -f.linear (1,0)
  let b := fun f : (ℝ × E) →ᵃ[ℝ] ℝ =>
    f.comp (LinearMap.inr ℝ ℝ E).toAffineMap
  obtain ⟨G,hG⟩ := strict_affine_projection F a b
  refine ⟨G,?_⟩
  intro x
  rw [← hG x]
  have hpoint (f : (ℝ × E) →ᵃ[ℝ] ℝ) (t : ℝ) :
      0 < f (t,x) ↔ a f*t < b f x := by
    have hh := affine_product_first_coordinate f t x
    change 0 < f (t,x) ↔ (-f.linear (1,0))*t < f (0,x)
    constructor <;> intro h <;> nlinarith only [hh,h]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,fun f hf => (hpoint f t).mp (ht f hf)⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,fun f hf => (hpoint f t).mpr (ht f hf)⟩

end GoldbachChowla
