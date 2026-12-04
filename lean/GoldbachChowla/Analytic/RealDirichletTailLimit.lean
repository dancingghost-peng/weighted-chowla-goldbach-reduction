import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Passing uniform finite interval bounds to the tail of an absolutely
convergent real series. This is used only to the right of the abscissa. -/

set_option autoImplicit false
open Filter
open scoped Topology BigOperators

namespace GoldbachChowla

theorem realDirichlet_sum_Icc_tendsto (f : ℕ → ℝ) (hf : Summable f) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 0 M, f n) atTop (𝓝 (∑' n, f n)) := by
  simpa only [Function.comp_def, Finset.range_eq_Ico, Finset.Ico_add_one_right_eq_Icc] using
    hf.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

theorem realDirichlet_sum_Icc_sub (f : ℕ → ℝ) {N M : ℕ} (hNM : N ≤ M) :
    (∑ n ∈ Finset.Icc 0 M, f n) - (∑ n ∈ Finset.Icc 0 N, f n) =
      ∑ n ∈ Finset.Ioc N M, f n := by
  have hs : Finset.Icc 0 N ⊆ Finset.Icc 0 M :=
    Finset.Icc_subset_Icc (by rfl) hNM
  rw [← Finset.sum_sdiff_eq_sub hs]
  congr 1
  ext n
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem abs_tsum_sub_sum_Icc_le_of_Ioc_bound (f : ℕ → ℝ) (hf : Summable f)
    (N : ℕ) (B : ℝ)
    (hB : ∀ M : ℕ, N ≤ M → |∑ n ∈ Finset.Ioc N M, f n| ≤ B) :
    |(∑' n, f n) - ∑ n ∈ Finset.Icc 0 N, f n| ≤ B := by
  apply le_of_tendsto ((realDirichlet_sum_Icc_tendsto f hf).sub_const
    (∑ n ∈ Finset.Icc 0 N, f n)).abs
  filter_upwards [eventually_ge_atTop N] with M hM
  rw [realDirichlet_sum_Icc_sub f hM]
  exact hB M hM

end GoldbachChowla
