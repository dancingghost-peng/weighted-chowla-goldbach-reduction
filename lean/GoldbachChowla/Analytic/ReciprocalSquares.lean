import GoldbachChowla.Analytic.SingularSeriesPositive
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Reciprocal-square tail bounds used by the local Paper A divisor-tail
proof. The integral comparison from its newer Mathlib is replaced here
by a finite telescoping proof checked in Lean 4.24. -/
noncomputable section
open Finset Nat
open scoped BigOperators
set_option autoImplicit false
namespace GoldbachChowla

private theorem inverse_square_step (x : ℝ) (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  apply (div_le_iff₀ (sq_pos_of_pos (show 0 < x+1 by linarith))).mpr
  field_simp
  nlinarith

private theorem inverse_square_tail_prefix (K R : ℕ) (hK : 0 < K) :
    (∑ n ∈ range R, 1 / ((n + K + 1 : ℕ) : ℝ)^2) ≤
      1/(K : ℝ) - 1/((R+K : ℕ) : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have hx : (0 : ℝ) < (R+K : ℕ) := by exact_mod_cast (show 0 < R+K by omega)
    have hstep := inverse_square_step ((R+K : ℕ) : ℝ) hx
    push_cast at hstep ⊢
    push_cast at ih
    convert add_le_add ih hstep using 1
    ring

theorem paper_inverse_square_tail_integral (K : ℕ) (hK : 0 < K) :
    (∑' n : ℕ, 1 / ((n + K + 1 : ℕ) : ℝ)^2) ≤ 1/(K : ℝ) := by
  have hbase : Summable (fun n : ℕ => 1/(n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hinj : Function.Injective (fun n : ℕ => n+K+1) := by
    intro i j hij
    dsimp only at hij
    omega
  have hs' : Summable (fun n : ℕ => 1/((n+K+1 : ℕ) : ℝ)^2) :=
    hbase.comp_injective hinj
  apply hs'.tsum_le_of_sum_range_le
  intro R
  exact (inverse_square_tail_prefix K R hK).trans
    (sub_le_self _ (by positivity))

theorem paper_inverse_square_tail_le_two_div (m : ℕ) (hm : 0 < m) :
    (∑' n : ℕ, 1 / ((n + m : ℕ) : ℝ) ^ 2) ≤ 2 / (m : ℝ) := by
  have hbase : Summable (fun n : ℕ => 1/(n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hinj : Function.Injective (fun n : ℕ => n+m) := by
    intro i j hij
    dsimp only at hij
    omega
  have hSummable : Summable (fun n : ℕ => 1/((n+m : ℕ) : ℝ)^2) :=
    hbase.comp_injective hinj
  have hTail := paper_inverse_square_tail_integral m hm
  have hSplit := hSummable.tsum_eq_zero_add
  have hRearrange : (∑' n : ℕ, 1 / ((n + m : ℕ) : ℝ) ^ 2) =
      1 / (m : ℝ) ^ 2 + ∑' n : ℕ, 1 / ((n + m + 1 : ℕ) : ℝ) ^ 2 := by
    simpa only [zero_add, Nat.add_assoc, Nat.add_comm 1 m] using hSplit
  rw [hRearrange]
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hInv : 1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
    apply one_div_le_one_div_of_le (by linarith : (0 : ℝ) < m)
    nlinarith
  calc
    _ ≤ 1 / (m : ℝ) ^ 2 + 1 / (m : ℝ) := add_le_add le_rfl hTail
    _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := add_le_add hInv le_rfl
    _ = _ := by ring

end GoldbachChowla
