import GoldbachChowla.Analytic.FiniteAffineBoundary
import GoldbachChowla.Analytic.FiniteAffineSimple
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi

/-! Proper hyperplanes in the actual finite coordinate space have volume
zero.  Exact finite affine simple functions are locally constant outside
a finite family of such hyperplanes. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Set Filter Topology MeasureTheory

namespace GoldbachChowla

theorem volume_affine_zero {m : ℕ} (f : (Fin m → ℝ) →ᵃ[ℝ] ℝ)
    (hf : f.linear ≠ 0) : volume {x : Fin m → ℝ | f x = 0} = 0 := by
  let H : AffineSubspace ℝ (Fin m → ℝ) := ({0} : AffineSubspace ℝ ℝ).comap f
  have hH : H ≠ ⊤ := by
    intro htop
    have heq : f = AffineMap.const ℝ (Fin m → ℝ) 0 := by
      ext x
      have hx : x ∈ H := by rw [htop]; trivial
      change f x = 0
      exact AffineSubspace.eq_of_mem_singleton (show f x ∈ ({0} : AffineSubspace ℝ ℝ) from hx)
    exact hf (by rw [heq,AffineMap.const_linear])
  have heq : (H : Set (Fin m → ℝ)) = {x : Fin m → ℝ | f x = 0} := by
    ext x
    change f x ∈ ({0} : AffineSubspace ℝ ℝ) ↔ f x = 0
    exact AffineSubspace.mem_singleton_iff (f x) 0
  rw [← heq]
  exact Measure.addHaar_affineSubspace volume H hH

theorem FiniteAffineBoundary.volume_frontier {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : FiniteAffineBoundary S) : volume (frontier S) = 0 := by
  obtain ⟨F,hF,hcover⟩ := hS
  have hnull : volume (⋃ f ∈ F, {x : Fin m → ℝ | f x = 0}) = 0 := by
    exact (measure_biUnion_null_iff F.countable_toSet).mpr
      (fun f hf => volume_affine_zero f (hF f hf))
  apply measure_mono_null _ hnull
  intro x hx
  obtain ⟨f,hf,hfx⟩ := hcover x hx
  exact Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hf,hfx⟩⟩

theorem FiniteAffineUnion.volume_frontier {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : FiniteAffineUnion S) : volume (frontier S) = 0 :=
  hS.finiteAffineBoundary.volume_frontier

theorem FiniteAffineSimple.locally_constant_off_hyperplanes {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} (hf : FiniteAffineSimple f) :
    ∃ H : Finset ((Fin m → ℝ) →ᵃ[ℝ] ℝ), (∀ g ∈ H, g.linear ≠ 0) ∧
      ∀ x : Fin m → ℝ, (∀ g ∈ H, g x ≠ 0) →
        ∀ᶠ y in 𝓝 x, f y = f x := by
  let I := {c : ℝ // c ∈ Set.range f}
  haveI : Finite I := hf.1.to_subtype
  letI := Fintype.ofFinite I
  have hlevels (c : I) : FiniteAffineBoundary {x : Fin m → ℝ | f x = c.val} :=
    (hf.2 c.val).finiteAffineBoundary
  choose F hF hcover using hlevels
  let H : Finset ((Fin m → ℝ) →ᵃ[ℝ] ℝ) := Finset.univ.biUnion F
  have hproper : ∀ g ∈ H, g.linear ≠ 0 := by
    intro g hg
    obtain ⟨c,hc,hcg⟩ := Finset.mem_biUnion.mp hg
    exact hF c g hcg
  refine ⟨H,hproper,?_⟩
  intro x hx
  let c : I := ⟨f x,⟨x,rfl⟩⟩
  have hnot : x ∉ frontier {y : Fin m → ℝ | f y = f x} := by
    intro hfront
    obtain ⟨g,hg,hgx⟩ := hcover c x hfront
    exact hx g (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ c,hg⟩) hgx
  have hmem : x ∈ interior {y : Fin m → ℝ | f y = f x} := by
    by_contra h
    exact hnot ((mem_frontier_iff_notMem_interior (show x ∈ {y : Fin m → ℝ | f y = f x} from rfl)).mpr h)
  exact mem_interior_iff_mem_nhds.mp hmem

end GoldbachChowla
