import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

structure Shell where
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  left_lt_right : left < right
  right_lt_one : right < 1
  dyadic : right ≤ 2 * left

def shellMem (s : Shell) (N n : ℕ) : Prop :=
  s.left * (N : ℝ) < n ∧ (n : ℝ) ≤ s.right * N

def shellLength (s : Shell) (N : ℕ) : ℝ := (s.right - s.left) * N

def thirdShell : Shell where
  left := 1/3
  right := 1/2
  left_pos := by norm_num
  left_lt_right := by norm_num
  right_lt_one := by norm_num
  dyadic := by norm_num

theorem shellLength_pos (s : Shell) {N : ℕ} (hN : 0 < N) : 0 < shellLength s N := by
  exact mul_pos (sub_pos.mpr s.left_lt_right) (by exact_mod_cast hN)

theorem shellMem_lt_target (s : Shell) {N n : ℕ} (hN : 0 < N)
    (hn : shellMem s N n) : n < N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have h := mul_lt_mul_of_pos_right s.right_lt_one hNp
  have h' : (n : ℝ) < N := lt_of_le_of_lt hn.2 (by simpa using h)
  exact_mod_cast h'

end GoldbachChowla
