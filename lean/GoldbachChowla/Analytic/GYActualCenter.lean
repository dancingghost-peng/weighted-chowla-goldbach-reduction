import GoldbachChowla.Analytic.GYUniform
import GoldbachChowla.Analytic.GYDecayCutoff

/-! The actual manuscript cutoff and center coefficient, using proved GY
estimates rather than an assumed square-root-logarithm error bound. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace GoldbachChowla

theorem actualGY_cutoff_log_precision (cutoffPow : ℕ) (P : ℝ) :
    ∃ C > 0, EventuallyEven (fun N =>
      |gyMassPartial (cutoff cutoffPow N-1) N| ≤ C/(Real.log N)^P ∧
      |gyLogPartial (cutoff cutoffPow N-1) N-singularSeries N| ≤ C/(Real.log N)^P) := by
  obtain ⟨C,hC,hGY⟩ := gyUniform_nat_log_precision (1/3) P (by norm_num)
  obtain ⟨N0,hRange⟩ := gy_actual_cutoff_range cutoffPow
  obtain ⟨N1,hGYAll⟩ := eventually_atTop.mp hGY
  refine ⟨C,hC,max (max N0 N1) 3,?_⟩
  intro N hN heven
  obtain ⟨hK,hKN,hLog⟩ := hRange N (by omega) heven
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hxpos : (0 : ℝ) < ((cutoff cutoffPow N-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < cutoff cutoffPow N-1 by omega)
  have hPower : (N : ℝ)^((1 : ℝ)/3) ≤ ((cutoff cutoffPow N-1 : ℕ) : ℝ) := by
    have hh := Real.exp_le_exp.mpr hLog
    rw [Real.exp_log hxpos] at hh
    rw [Real.rpow_def_of_pos hNpos]
    convert hh using 1
    congr 1
    ring
  exact hGYAll N (by omega) (cutoff cutoffPow N-1) hPower
    ((Nat.sub_le _ _).trans hKN) heven

theorem actual_centerCoefficient_log_precision (cutoffPow : ℕ) (H : ℝ) :
    EventuallyEven (fun N =>
      |centerCoefficient (cutoff cutoffPow N) N+singularSeries N| ≤ (Real.log N)^(-H)) := by
  obtain ⟨C,hC,N0,hGY⟩ := actualGY_cutoff_log_precision cutoffPow (H+3)
  obtain ⟨N1,hRange⟩ := gy_actual_cutoff_range cutoffPow
  have hL := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max 1 (2*C))
  obtain ⟨N2,hLAll⟩ := eventually_atTop.mp hL
  refine ⟨max (max (max N0 N1) N2) 3,?_⟩
  intro N hN heven
  obtain ⟨hMass,hLogSum⟩ := hGY N (by omega) heven
  obtain ⟨hK,hKN,hLogRange⟩ := hRange N (by omega) heven
  have hLarge := hLAll N (by omega)
  have hL1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hLarge
  have hL2 : 2*C ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hLarge
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ ((cutoff cutoffPow N-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ cutoff cutoffPow N-1 by omega)
  have hxN : ((cutoff cutoffPow N-1 : ℕ) : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr ((Nat.sub_le _ _).trans hKN)
  have hlog0 : 0 ≤ Real.log ((cutoff cutoffPow N-1 : ℕ) : ℝ) := Real.log_nonneg hx1
  have hlogN : Real.log ((cutoff cutoffPow N-1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by linarith) hxN
  have hc := centerCoefficient_error_of_gy_bounds (cutoff cutoffPow N) N hK
    (singularSeries N) (C/(Real.log N)^(H+3)) (C/(Real.log N)^(H+3)) hMass hLogSum
  rw [abs_of_nonneg hlog0] at hc
  have hSq : 2*C ≤ (Real.log (N : ℝ))^2 := by
    nlinarith only [hL1,hL2,sq_nonneg (Real.log (N : ℝ)-1)]
  have hNum : 2*C*Real.log (N : ℝ) ≤ (Real.log (N : ℝ))^3 := by
    have hh := mul_le_mul_of_nonneg_right hSq hLpos.le
    nlinarith only [hh]
  have hRatio : (Real.log (N : ℝ))^3/(Real.log (N : ℝ))^(H+3) = (Real.log (N : ℝ))^(-H) := by
    rw [← Real.rpow_ofNat _ 3,← Real.rpow_sub hLpos]
    congr 1
    ring
  calc
    _ ≤ Real.log ((cutoff cutoffPow N-1 : ℕ) : ℝ)*(C/(Real.log N)^(H+3))+C/(Real.log N)^(H+3) := hc
    _ ≤ Real.log (N : ℝ)*(C/(Real.log N)^(H+3))+C/(Real.log N)^(H+3) := by
      gcongr
    _ = (Real.log (N : ℝ)+1)*C/(Real.log N)^(H+3) := by ring
    _ ≤ (2*Real.log (N : ℝ))*C/(Real.log N)^(H+3) := by
      gcongr
      linarith
    _ = (2*C*Real.log (N : ℝ))/(Real.log N)^(H+3) := by ring
    _ ≤ (Real.log (N : ℝ))^3/(Real.log N)^(H+3) :=
      div_le_div_of_nonneg_right hNum (Real.rpow_nonneg hLpos.le _)
    _ = _ := hRatio

end GoldbachChowla
