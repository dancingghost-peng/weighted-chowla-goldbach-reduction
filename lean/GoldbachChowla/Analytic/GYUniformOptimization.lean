import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Elementary uniform optimization of the polynomial tail in the GY
convolution, after choosing the split at N^(rho/2). -/
set_option autoImplicit false
noncomputable section
open Filter Asymptotics

namespace GoldbachChowla

theorem gy_split_square {N ρ : ℝ} (hN : 0 ≤ N) : (N^(ρ/2))^2 = N^ρ := by
  rw [← Real.rpow_ofNat _ 2,← Real.rpow_mul hN]
  congr 1
  ring

theorem gy_polylog_power_tail (δ : ℝ) (hδ : 0 < δ) (P : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      (1+Real.log X)^2*X^(-δ) ≤ 1/(Real.log X)^P := by
  have hlo : (fun X : ℝ => (Real.log X)^(P+2)) =o[atTop] (fun X : ℝ => X^δ) :=
    isLittleO_log_rpow_rpow_atTop (P+2) hδ
  filter_upwards [hlo.bound (by norm_num : (0 : ℝ) < 1/4),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0 : ℝ)] with X hb hlog hX
  have hlogpos : 0 < Real.log X := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX.le _)] at hb
  have hlogpow : (Real.log X)^2*(Real.log X)^P = (Real.log X)^(P+2) := by
    rw [← Real.rpow_ofNat _ 2,← Real.rpow_add hlogpos]
    congr 1
    ring
  have hXpow : X^δ*X^(-δ) = 1 := by rw [← Real.rpow_add hX]; simp
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos P)).mpr
  calc
    ((1+Real.log X)^2*X^(-δ))*(Real.log X)^P ≤
        (4*(Real.log X)^2*X^(-δ))*(Real.log X)^P := by
      gcongr
      nlinarith
    _ = 4*(Real.log X)^(P+2)*X^(-δ) := by rw [← hlogpow]; ring
    _ ≤ 4*((1/4)*X^δ)*X^(-δ) := by gcongr
    _ = 1 := by rw [show 4*((1/4)*X^δ)*X^(-δ) = X^δ*X^(-δ) by ring,hXpow]

theorem gy_split_quarter_power {N ρ : ℝ} (hN : 0 < N) :
    (N^(ρ/2))^(-(1 : ℝ)/4)*N^(ρ/16) = N^(-ρ/16) := by
  rw [← Real.rpow_mul hN.le,← Real.rpow_add hN]
  congr 1
  ring

theorem gy_head_log_identity {L ρ P C : ℝ} (hL : 0 < L) (hρ : 0 < ρ) :
    (C/((ρ/2)*L)^(P+2))*(4*L^2) =
      (4*C/(ρ/2)^(P+2))/L^P := by
  have hρ2 : 0 < ρ/2 := by positivity
  rw [Real.mul_rpow hρ2.le hL.le,Real.rpow_add hL P 2,Real.rpow_ofNat]
  have hL2 : L^2 ≠ 0 := by positivity
  have ha : (ρ/2)^(P+2) ≠ 0 := (Real.rpow_pos_of_pos hρ2 _).ne'
  have hb : L^P ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  field_simp [hL2,ha,hb]
  <;> ring

end GoldbachChowla
