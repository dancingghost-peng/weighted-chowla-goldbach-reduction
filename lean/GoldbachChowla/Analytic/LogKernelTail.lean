import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Exact integrable logarithmic tails used in finite Abel summation. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory

namespace GoldbachChowla

private theorem logKernelTail_eq (p : ℕ) (t : ℝ) :
    1 / (t * (Real.log t) ^ (p + 2)) =
      t⁻¹ • (Real.log t) ^ (-((p + 2 : ℕ) : ℝ)) := by
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, smul_eq_mul]
  simp [div_eq_mul_inv, mul_comm]

theorem logKernelTail_nonneg (p : ℕ) {t : ℝ} (ht : 1 < t) :
    0 ≤ 1 / (t * (Real.log t) ^ (p + 2)) := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hlog : 0 < Real.log t := Real.log_pos ht
  positivity

theorem logKernelTail_integrable (p : ℕ) (a : ℝ) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => 1 / (t * (Real.log t) ^ (p + 2))) (Ioi a) := by
  have he : -((p + 2 : ℕ) : ℝ) < -1 := by
    push_cast
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hi := integrableOn_Ioi_rpow_of_lt he (Real.log_pos ha)
  have hsub := (integrableOn_comp_log_Ioi
    (fun y : ℝ => y ^ (-((p + 2 : ℕ) : ℝ)))
    (lt_trans zero_lt_one ha)).mpr hi
  simpa only [← logKernelTail_eq] using hsub

theorem logKernelTail_integral (p : ℕ) (a : ℝ) (ha : 1 < a) :
    (∫ t : ℝ in Ioi a, 1 / (t * (Real.log t) ^ (p + 2))) =
      1 / (((p + 1 : ℕ) : ℝ) * (Real.log a) ^ (p + 1)) := by
  have he : -((p + 2 : ℕ) : ℝ) < -1 := by
    push_cast
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  calc
    _ = ∫ t : ℝ in Ioi a, t⁻¹ • (Real.log t) ^ (-((p + 2 : ℕ) : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => logKernelTail_eq p t)
    _ = ∫ y : ℝ in Ioi (Real.log a), y ^ (-((p + 2 : ℕ) : ℝ)) :=
      integral_comp_log_Ioi (fun y : ℝ => y ^ (-((p + 2 : ℕ) : ℝ)))
        (lt_trans zero_lt_one ha)
    _ = -(Real.log a) ^ (-((p + 2 : ℕ) : ℝ) + 1) /
        (-((p + 2 : ℕ) : ℝ) + 1) :=
      integral_Ioi_rpow_of_lt he (Real.log_pos ha)
    _ = _ := by
      have hshift : -((p + 2 : ℕ) : ℝ) + 1 = -((p + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hshift, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
      simp only [neg_div_neg_eq, one_div, mul_inv]
      ring

theorem logKernelTail_integrable_Ioc (p : ℕ) (a b : ℝ) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => 1 / (t * (Real.log t) ^ (p + 2))) (Ioc a b) :=
  (logKernelTail_integrable p a ha).mono_set Ioc_subset_Ioi_self

theorem logKernelTail_integral_Ioc_le (p : ℕ) (a b : ℝ) (ha : 1 < a)
    (_hab : a ≤ b) :
    (∫ t : ℝ in Ioc a b, 1 / (t * (Real.log t) ^ (p + 2))) ≤
      1 / (((p + 1 : ℕ) : ℝ) * (Real.log a) ^ (p + 1)) := by
  rw [← logKernelTail_integral p a ha]
  apply setIntegral_mono_set (logKernelTail_integrable p a ha)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => logKernelTail_nonneg p (ha.trans ht))
  · exact Filter.Eventually.of_forall Ioc_subset_Ioi_self

end GoldbachChowla
