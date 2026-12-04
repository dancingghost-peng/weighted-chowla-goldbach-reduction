import GoldbachChowla.Analytic.WheelLocal
import Mathlib.Algebra.BigOperators.Intervals

/-! A coarse polynomial logarithmic bound for the actual wheel multiplier.
This elementary telescoping bound is enough to pay fixed-precision BV errors;
it does not require Mertens' product theorem. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem full_integer_wheel_product (m : ℕ) (hm : 1 ≤ m) :
    (∏ p ∈ Finset.Icc 2 m, (p : ℝ) / ((p : ℝ)-1)) = m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    push_cast
    field_simp [hm0]
    ring

theorem full_integer_wheel_product_all (m : ℕ) :
    (∏ p ∈ Finset.Icc 2 m, (p : ℝ) / ((p : ℝ)-1)) = max 1 (m : ℝ) := by
  by_cases hm : 1 ≤ m
  · rw [full_integer_wheel_product m hm, max_eq_right (by exact_mod_cast hm)]
  · have hm0 : m = 0 := by omega
    subst m
    norm_num

theorem wheelMultiplier_le_floor (a N : ℕ) :
    wheelMultiplier a N ≤ max 1 (⌊wheelLimit a N⌋₊ : ℝ) := by
  classical
  rw [wheelMultiplier_eq_prod]
  unfold wheelPrimes
  rw [Finset.prod_filter]
  calc
    _ ≤ ∏ p ∈ Finset.Icc 2 ⌊wheelLimit a N⌋₊, (p : ℝ) / ((p : ℝ)-1) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        split_ifs
        · exact div_nonneg (Nat.cast_nonneg p) (by linarith)
        · exact zero_le_one
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        split_ifs
        · exact le_rfl
        · apply (le_div_iff₀ (show 0 < (p : ℝ)-1 by linarith)).mpr
          linarith
    _ = _ := full_integer_wheel_product_all _

theorem wheelMultiplier_le_log_power (a N : ℕ) :
    wheelMultiplier a N ≤ 1 + (Real.log N)^a := by
  change wheelMultiplier a N ≤ 1 + wheelLimit a N
  have hw : 0 ≤ wheelLimit a N := pow_nonneg (Real.log_natCast_nonneg N) a
  have hf : (⌊wheelLimit a N⌋₊ : ℝ) ≤ wheelLimit a N := Nat.floor_le hw
  apply (wheelMultiplier_le_floor a N).trans
  apply max_le
  · linarith
  · linarith

theorem wheelLocalFactor_le_log_power (a N : ℕ) :
    wheelLocalFactor a N ≤ 1 + (Real.log N)^a :=
  (wheelLocalFactor_le_multiplier a N).trans (wheelMultiplier_le_log_power a N)

end GoldbachChowla
