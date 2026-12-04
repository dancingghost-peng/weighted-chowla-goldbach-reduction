import GoldbachChowla.Source.SmallFactorCancellation
import GoldbachChowla.Basic.Parameters

/-! The actual source has an unconditional L1 and center bound. These finite
bounds are the input needed when multiplying a center-coefficient error by
the signed center; they do not supply any distribution estimate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

def sourceL1 (F : Source) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, |F N n|

def sourceUniformConstant : ℝ := (16/5 : ℝ) * 2^16

theorem sourceUniformConstant_pos : 0 < sourceUniformConstant := by
  norm_num [sourceUniformConstant]

theorem sourceL1_nonneg (F : Source) (N : ℕ) : 0 ≤ sourceL1 F N := by
  exact Finset.sum_nonneg (fun n _ => abs_nonneg (F N n))

theorem sourceL1_le_uniform (F : Source) (N : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ n ∈ Finset.Ico 1 N, |F N n| ≤ A) :
    sourceL1 F N ≤ (N : ℝ) * A := by
  calc
    _ ≤ ∑ _n ∈ Finset.Ico 1 N, A := Finset.sum_le_sum hF
    _ = ((Finset.Ico 1 N).card : ℝ) * A := by simp
    _ ≤ (N : ℝ) * A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast (show (Finset.Ico 1 N).card ≤ N by simp)

theorem center_abs_le_sourceL1 (F : Source) (N : ℕ) :
    |center F N| ≤ sourceL1 F N := by
  unfold center sourceL1
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [abs_mul]
  have hmu : |muR (N-n)| ≤ 1 := by
    unfold muR
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := N-n))
  simpa using mul_le_mul_of_nonneg_left hmu (abs_nonneg (F N n))

theorem actualSource_sourceL1_le (s : Shell) (N : ℕ) :
    sourceL1 (actualSource s) N ≤
      sourceUniformConstant * (N : ℝ) * Real.log N := by
  have hA : 0 ≤ Real.log (N : ℝ) * sourceUniformConstant :=
    mul_nonneg (Real.log_natCast_nonneg N) (le_of_lt sourceUniformConstant_pos)
  have h := sourceL1_le_uniform (actualSource s) N
    (Real.log N * sourceUniformConstant) hA
    (fun n hn => actualSource_abs_le_uniform_log_target s N n hn)
  calc
    _ ≤ (N : ℝ) * (Real.log N * sourceUniformConstant) := h
    _ = _ := by ring

theorem actualSource_center_abs_le (s : Shell) (N : ℕ) :
    |center (actualSource s) N| ≤
      sourceUniformConstant * (N : ℝ) * Real.log N :=
  (center_abs_le_sourceL1 (actualSource s) N).trans (actualSource_sourceL1_le s N)

theorem actual_center_correction_abs_le (s : Shell) (N K : ℕ) (e : ℝ)
    (hcoeff : |centerCoefficient K N + singularSeries N| ≤ e) :
    |(centerCoefficient K N + singularSeries N) * center (actualSource s) N| ≤
      e * (sourceUniformConstant * (N : ℝ) * Real.log N) := by
  rw [abs_mul]
  exact mul_le_mul hcoeff (actualSource_center_abs_le s N) (abs_nonneg _)
    (le_trans (abs_nonneg _) hcoeff)

end GoldbachChowla
