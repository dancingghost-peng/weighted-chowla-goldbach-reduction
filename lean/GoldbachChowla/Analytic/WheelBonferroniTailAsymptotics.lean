import GoldbachChowla.Analytic.WheelBonferroniDensityActual
import GoldbachChowla.Analytic.ElementaryAsymptotics

/-! An explicit even truncation gives every fixed logarithmic precision for
the actual wheel density. Only the integer harmonic bound is used. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter

namespace GoldbachChowla

def wheelBonferroniOrder (D N : ℕ) : ℕ :=
  2 * ⌈(D : ℝ)*Real.log (Real.log N)⌉₊

theorem wheelBonferroniOrder_even (D N : ℕ) : Even (wheelBonferroniOrder D N) := by
  refine ⟨⌈(D : ℝ)*Real.log (Real.log N)⌉₊, ?_⟩
  simp only [wheelBonferroniOrder, two_mul]

theorem half_le_log_two : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1/2)
  norm_num [Real.log_div] at h
  linarith

theorem wheelBonferroniOrder_lower (D N : ℕ) :
    (D : ℝ)*Real.log (Real.log N) ≤
      ((wheelBonferroniOrder D N + 1 : ℕ) : ℝ)*Real.log 2 := by
  have hc := Nat.le_ceil ((D : ℝ)*Real.log (Real.log N))
  have hn : (0 : ℝ) ≤ (⌈(D : ℝ)*Real.log (Real.log N)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left half_le_log_two
    (show 0 ≤ 2*(⌈(D : ℝ)*Real.log (Real.log N)⌉₊ : ℝ)+1 by positivity)
  unfold wheelBonferroniOrder
  push_cast
  nlinarith

theorem wheelBonferroniOrder_upper (D N : ℕ) (ht : 0 ≤ Real.log (Real.log N)) :
    (wheelBonferroniOrder D N : ℝ) ≤ 2*((D : ℝ)*Real.log (Real.log N)+1) := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (D : ℝ)*Real.log (Real.log N) by positivity)
  unfold wheelBonferroniOrder
  push_cast
  linarith

theorem wheelReciprocalMass_le_one_add_loglog (a N : ℕ) (hL : 1 ≤ Real.log N) :
    wheelReciprocalMass a N ≤ 1 + (a : ℝ)*Real.log (Real.log N) := by
  have hw : 1 ≤ wheelLimit a N := one_le_pow₀ hL
  have hf1 : 1 ≤ ⌊wheelLimit a N⌋₊ := (Nat.one_le_floor_iff _).mpr hw
  have hfpos : (0 : ℝ) < (⌊wheelLimit a N⌋₊ : ℝ) := by exact_mod_cast hf1
  have hlog := Real.log_le_log hfpos (Nat.floor_le (show 0 ≤ wheelLimit a N by linarith))
  rw [wheelLimit, Real.log_pow] at hlog
  apply (wheelReciprocalMass_le_one_add_log_floor a N).trans
  simpa only [wheelLimit] using add_le_add (le_refl (1 : ℝ)) hlog

theorem wheelDensityTruncation_exponential_le_log_power (a A N : ℕ)
    (hL : 2 ≤ Real.log N) (ht : 2 ≤ Real.log (Real.log N)) :
    wheelMultiplier a N * Real.exp (2*wheelReciprocalMass a N) /
      (2 : ℝ)^(wheelBonferroniOrder (A+3*a+2) N+1) ≤ 1/(Real.log N)^A := by
  let L := Real.log (N : ℝ)
  let t := Real.log L
  let r := wheelBonferroniOrder (A+3*a+2) N
  have hLpos : 0 < L := by dsimp [L]; linarith
  have hLone : 1 ≤ L := by dsimp [L]; linarith
  have hp : 1 ≤ L^a := one_le_pow₀ hLone
  have hm := wheelMultiplier_le_log_power a N
  have hextra : 0 ≤ (L-2)*L^a := mul_nonneg (by dsimp [L]; linarith) (by positivity)
  have hM : wheelMultiplier a N ≤ L^(a+1) := by
    rw [pow_succ]
    dsimp [L] at hp hextra ⊢
    nlinarith
  have hS := wheelReciprocalMass_le_one_add_loglog a N (by linarith)
  have hE : Real.exp (2*wheelReciprocalMass a N) ≤
      Real.exp (((2*a+1 : ℕ) : ℝ)*t) := by
    apply Real.exp_le_exp.mpr
    dsimp [t, L]
    push_cast
    nlinarith
  have hpow : L^(a+1) = Real.exp (((a+1 : ℕ) : ℝ)*t) := by
    rw [Real.exp_nat_mul, Real.exp_log hLpos]
  have hnum : wheelMultiplier a N * Real.exp (2*wheelReciprocalMass a N) ≤
      Real.exp (((3*a+2 : ℕ) : ℝ)*t) := by
    calc
      _ ≤ L^(a+1)*Real.exp (((2*a+1 : ℕ) : ℝ)*t) :=
        mul_le_mul hM hE (Real.exp_pos _).le (by positivity)
      _ = _ := by
        rw [hpow, ← Real.exp_add]
        congr 1
        push_cast
        ring
  have hden : (2 : ℝ)^(r+1) = Real.exp (((r+1 : ℕ) : ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hr := wheelBonferroniOrder_lower (A+3*a+2) N
  calc
    _ ≤ Real.exp (((3*a+2 : ℕ) : ℝ)*t)/(2 : ℝ)^(r+1) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = Real.exp (((3*a+2 : ℕ) : ℝ)*t - ((r+1 : ℕ) : ℝ)*Real.log 2) := by
      rw [hden, Real.exp_sub]
    _ ≤ Real.exp (-(A : ℝ)*t) := by
      apply Real.exp_le_exp.mpr
      change ((A+3*a+2 : ℕ) : ℝ)*t ≤ ((r+1 : ℕ) : ℝ)*Real.log 2 at hr
      push_cast at hr ⊢
      linarith
    _ = 1/L^A := by
      rw [show -(A : ℝ)*t = -((A : ℝ)*t) by ring, Real.exp_neg,
        Real.exp_nat_mul, Real.exp_log hLpos]
      simp only [one_div]

theorem wheelDensityTruncation_error_le_log_power_of_order (a A N j : ℕ)
    (hL : 2 ≤ Real.log N) (ht : 2 ≤ Real.log (Real.log N))
    (hj : wheelBonferroniOrder (A+3*a+2) N ≤ j) :
    |wheelDensityTruncation a N j - wheelLocalFactor a N| ≤ 1/(Real.log N)^A := by
  apply (wheelDensityTruncation_error_le_exponential a N j).trans
  apply le_trans _ (wheelDensityTruncation_exponential_le_log_power a A N hL ht)
  apply div_le_div_of_nonneg_left
    (mul_nonneg (wheelMultiplier_nonneg a N) (Real.exp_pos _).le)
    (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hj)

theorem wheelDensityTruncation_error_le_log_power (a A N : ℕ)
    (hL : 2 ≤ Real.log N) (ht : 2 ≤ Real.log (Real.log N)) :
    |wheelDensityTruncation a N (wheelBonferroniOrder (A+3*a+2) N) -
      wheelLocalFactor a N| ≤ 1/(Real.log N)^A :=
  wheelDensityTruncation_error_le_log_power_of_order a A N _ hL ht le_rfl

theorem eventually_wheelDensityTruncation_error_le_log_power (a A : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      |wheelDensityTruncation a N (wheelBonferroniOrder (A+3*a+2) N) -
        wheelLocalFactor a N| ≤ 1/(Real.log N)^A := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop 2, ht.eventually_ge_atTop 2] with N hN htN
  exact wheelDensityTruncation_error_le_log_power a A N hN htN

end GoldbachChowla
