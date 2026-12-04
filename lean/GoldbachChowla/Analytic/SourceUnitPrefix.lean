import GoldbachChowla.Analytic.SourceUnitProjection

/-! The extra unit projection changes every actual source prefix by at
most its proved nonunit mass, uniformly before taking any modulus sum. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace GoldbachChowla

theorem actualSource_prefix_unit_projection_error (s : Shell) (N q y : ℕ) (hy : y ≤ N) :
    |(∑ n ∈ Finset.Icc 1 y, actualSource s N n)-
      (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), actualSource s N n)| ≤
      sourceNonunitMass s N q := by
  let A := (Finset.Icc 1 y).filter (fun n => ¬ n.Coprime q)
  let B := A.filter (fun n => actualSource s N n ≠ 0)
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 y)
    (fun n => n.Coprime q) (fun n => actualSource s N n)
  have heq : (∑ n ∈ Finset.Icc 1 y, actualSource s N n)-
      (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), actualSource s N n) =
      ∑ n ∈ A, actualSource s N n := by
    change _ = ∑ n ∈ (Finset.Icc 1 y).filter (fun n => ¬ n.Coprime q), actualSource s N n
    linarith only [hsplit]
  have hsum : (∑ n ∈ A, |actualSource s N n|) = ∑ n ∈ B, |actualSource s N n| := by
    dsimp only [B]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hF : actualSource s N n = 0 <;> simp [hF]
  have hsub : B ⊆ sourceNonunitSet s N q := by
    intro n hn
    obtain ⟨hnA,hF⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnrange,hnq⟩ := Finset.mem_filter.mp hnA
    obtain ⟨hn1,hny⟩ := Finset.mem_Icc.mp hnrange
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1,hny.trans hy⟩,hF,hnq⟩
  rw [heq]
  calc
    _ ≤ ∑ n ∈ A, |actualSource s N n| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ B, |actualSource s N n| := hsum
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => abs_nonneg _)

theorem actualSource_prefix_unit_projection_log_precision (s : Shell) (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ N →
      ∀ y : ℕ, y ≤ N →
        |(∑ n ∈ Finset.Icc 1 y, actualSource s N n)-
          (∑ n ∈ (Finset.Icc 1 y).filter (fun n => n.Coprime q), actualSource s N n)| ≤
          C*N/(Real.log N)^P := by
  obtain ⟨C,hC,hbound⟩ := sourceNonunitMass_log_precision s P
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with N hN
  intro q hq hqN y hy
  exact (actualSource_prefix_unit_projection_error s N q y hy).trans (hN q hq hqN)

end GoldbachChowla
