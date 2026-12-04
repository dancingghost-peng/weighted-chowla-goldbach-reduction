import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! The finite positive-prefix form of Abel's inequality, with literal
inclusive natural endpoints. This adapter uses no integration. -/

set_option autoImplicit false
open scoped BigOperators

namespace GoldbachChowla

theorem sum_Icc_one_eq_sum_range_succ (f : ℕ → ℝ) (Y : ℕ) :
    (∑ n ∈ Finset.Icc 1 Y, f n) = ∑ i ∈ Finset.range Y, f (i + 1) := by
  have hset : Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm]

theorem abs_sum_Icc_mul_le_of_abs_prefix_le (a w : ℕ → ℝ) (Y : ℕ) (E : ℝ)
    (hpref : ∀ y ≤ Y, |∑ n ∈ Finset.Icc 1 y, a n| ≤ E)
    (hw0 : ∀ n, 0 ≤ w n) (hw : AntitoneOn w (Set.Icc 1 Y)) :
    |∑ n ∈ Finset.Icc 1 Y, a n * w n| ≤ E * w 1 := by
  rw [sum_Icc_one_eq_sum_range_succ]
  apply Finset.abs_sum_mul_le_mul_of_abs_sum_range_le
    (f := fun i => a (i + 1)) (g := fun i => w (i + 1))
  · intro y hy
    simpa only [sum_Icc_one_eq_sum_range_succ] using hpref y hy
  · intro i
    exact hw0 (i + 1)
  · intro i hi j hj hij
    change i < Y at hi
    change j < Y at hj
    apply hw
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · omega

end GoldbachChowla
