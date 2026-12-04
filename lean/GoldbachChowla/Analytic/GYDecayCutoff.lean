import GoldbachChowla.Analytic.GYDecay

/-! The actual fixed cutoff lies in the classical GY logarithmic range.
This geometric range is proved from the cutoff definition. The final
application still explicitly assumes the two classical GY partial-sum
estimates, which have not been proved in this project. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics Topology

namespace GoldbachChowla

private theorem gy_sixth_power_two (N : ℕ) :
    ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
  calc
    _ = ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (2 : ℝ) := (Real.rpow_ofNat _ 2).symm
    _ = (N : ℝ) ^ ((1 / 6 : ℝ) * 2) :=
      (Real.rpow_mul (Nat.cast_nonneg N) (1 / 6) 2).symm
    _ = _ := by norm_num

private theorem gy_sixth_power_three (N : ℕ) :
    ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℕ) = Real.sqrt N := by
  calc
    _ = ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (3 : ℝ) := (Real.rpow_ofNat _ 3).symm
    _ = (N : ℝ) ^ ((1 / 6 : ℝ) * 3) :=
      (Real.rpow_mul (Nat.cast_nonneg N) (1 / 6) 3).symm
    _ = (N : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    _ = Real.sqrt N := (Real.sqrt_eq_rpow _).symm

/-- For every fixed natural exponent, x = K - 1 eventually lies between
N^(1/3) and N; in particular its logarithm has a fixed positive power range. -/
theorem gy_actual_cutoff_range (cutoffPow : ℕ) :
    EventuallyEven (fun N =>
      2 ≤ cutoff cutoffPow N ∧ cutoff cutoffPow N ≤ N ∧
      (1 / 3 : ℝ) * Real.log N ≤ Real.log ((cutoff cutoffPow N-1 : ℕ) : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsixth : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop
  apply eventuallyEven_of_atTop
  filter_upwards [hlog.eventually_ge_atTop 1, hsixth.eventually_ge_atTop 2,
    (eventually_ge_atTop (3 : ℕ)), eventually_cutoff_le_target cutoffPow]
    with N hL hz hthree hupper
  let z : ℝ := (N : ℝ) ^ (1 / 6 : ℝ)
  have hzge : 2 ≤ z := hz
  have hzsq : 4 ≤ z ^ 2 := by nlinarith [sq_nonneg (z-2)]
  have hzmul : 0 ≤ (z-2) * z ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hzge) (sq_nonneg z)
  have hpow : (1 : ℝ) ≤ (Real.log N) ^ cutoffPow := one_le_pow₀ hL
  have hcut : Real.sqrt N ≤ (cutoff cutoffPow N : ℝ) := by
    calc
      Real.sqrt N = Real.sqrt N * 1 := by ring
      _ ≤ Real.sqrt N * (Real.log N) ^ cutoffPow :=
        mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
      _ ≤ (cutoff cutoffPow N : ℝ) := Nat.le_ceil _
  have hzcube : z ^ 3 = Real.sqrt N := gy_sixth_power_three N
  rw [← hzcube] at hcut
  have hk : 2 ≤ cutoff cutoffPow N := by
    exact_mod_cast (show (2 : ℝ) ≤ (cutoff cutoffPow N : ℝ) by nlinarith)
  have hpred : ((cutoff cutoffPow N-1 : ℕ) : ℝ) = (cutoff cutoffPow N : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ cutoff cutoffPow N by omega), Nat.cast_one]
  have hpower : (N : ℝ) ^ (1 / 3 : ℝ) ≤ ((cutoff cutoffPow N-1 : ℕ) : ℝ) := by
    rw [← gy_sixth_power_two N, hpred]
    change z ^ 2 ≤ (cutoff cutoffPow N : ℝ) - 1
    nlinarith
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcompare := Real.log_le_log (Real.rpow_pos_of_pos hNreal (1 / 3)) hpower
  rw [Real.log_rpow hNreal (1 / 3)] at hcompare
  exact ⟨hk, hupper, hcompare⟩

/-- Actual GY-to-center application for the manuscript cutoff and singular
series. Only the two deep exponential estimates remain hypotheses here. -/
theorem gy_actual_centerCoefficient_log_precision
    (cutoffPow : ℕ) (c A₀ A₁ H : ℝ)
    (hc : 0 < c) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (h₀ : EventuallyEven (fun N => |gyMassPartial (cutoff cutoffPow N-1) N| ≤
      A₀ * Real.exp (-c * Real.sqrt (Real.log ((cutoff cutoffPow N-1 : ℕ) : ℝ)))))
    (h₁ : EventuallyEven (fun N =>
      |gyLogPartial (cutoff cutoffPow N-1) N - singularSeries N| ≤
      A₁ * Real.exp (-c * Real.sqrt (Real.log ((cutoff cutoffPow N-1 : ℕ) : ℝ))))) :
    EventuallyEven (fun N =>
      |centerCoefficient (cutoff cutoffPow N) N + singularSeries N| ≤
        (Real.log N) ^ (-H)) := by
  have hrange := gy_actual_cutoff_range cutoffPow
  exact gy_centerCoefficient_log_precision_of_x_exp_bounds (cutoff cutoffPow)
    singularSeries c (1 / 3) A₀ A₁ H hc (by norm_num) hA₀ hA₁
    (EventuallyEven.mono hrange (fun _ h => ⟨h.1, h.2.1⟩))
    (EventuallyEven.mono hrange (fun _ h => h.2.2)) h₀ h₁

end GoldbachChowla
