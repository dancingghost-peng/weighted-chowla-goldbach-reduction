import GoldbachChowla.Analytic.WheelBonferroniTailAsymptotics
import GoldbachChowla.Analytic.WheelBonferroniModuli

/-! The explicit logarithmically growing truncation still has moduli in every
ordinary BV range. This is elementary growth comparison, not a BV estimate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Asymptotics

namespace GoldbachChowla

theorem eventually_wheelBonferroni_modulus_range (a D b : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((max 1 ⌊wheelLimit a N⌋₊ : ℕ) : ℝ)^(wheelBonferroniOrder D N+1) ≤
        Real.sqrt N/(Real.log N)^b := by
  let C : ℕ := 2*a*D+3*a+b
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp hL
  have hlo : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[atTop]
      (fun x : ℝ => x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop 2 (by norm_num)
  have hsmall := hL.eventually ((hlo.const_mul_left (2*(C : ℝ))).eventuallyLE)
  filter_upwards [hL.eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
    hsmall, Filter.eventually_ge_atTop 3] with N hL2 ht1 hsmall hN3
  change 1 ≤ Real.log (Real.log (N : ℝ)) at ht1
  let L := Real.log (N : ℝ)
  let t := Real.log L
  let r := wheelBonferroniOrder D N
  have hLp : 0 < L := by dsimp [L]; linarith
  have ht0 : 0 ≤ t := by dsimp [t, L]; linarith
  have hC0 : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
  have hsmall' : (C : ℝ)*t^2 ≤ L/2 := by
    rw [Real.rpow_ofNat, Real.rpow_one,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)),
      Real.norm_of_nonneg hLp.le] at hsmall
    dsimp [t, L]
    linarith
  have hru := wheelBonferroniOrder_upper D N ht0
  have hrmul := mul_le_mul_of_nonneg_right hru
    (show 0 ≤ (a : ℝ)*t by positivity)
  have hlinear := mul_le_mul_of_nonneg_left
    (show t ≤ t^2 by dsimp [t, L]; nlinarith)
    (show 0 ≤ (3*(a : ℝ)+(b : ℝ)) by positivity)
  have hexp : ((r+1 : ℕ) : ℝ)*(a : ℝ)*t+(b : ℝ)*t ≤ L/2 := by
    calc
      ((r+1 : ℕ) : ℝ)*(a : ℝ)*t+(b : ℝ)*t =
          (r : ℝ)*((a : ℝ)*t)+((a : ℝ)+(b : ℝ))*t := by push_cast; ring
      _ ≤ (2*((D : ℝ)*t+1))*((a : ℝ)*t)+((a : ℝ)+(b : ℝ))*t := by
        exact add_le_add hrmul le_rfl
      _ = 2*(a : ℝ)*(D : ℝ)*t^2+(3*(a : ℝ)+(b : ℝ))*t := by ring
      _ ≤ 2*(a : ℝ)*(D : ℝ)*t^2+(3*(a : ℝ)+(b : ℝ))*t^2 :=
        add_le_add le_rfl hlinear
      _ = (C : ℝ)*t^2 := by dsimp [C]; push_cast; ring
      _ ≤ L/2 := hsmall'
  have hH : ((max 1 ⌊wheelLimit a N⌋₊ : ℕ) : ℝ) ≤ L^a := by
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le
    · exact one_le_pow₀ (show 1 ≤ L by dsimp [L]; linarith)
    · exact Nat.floor_le (pow_nonneg hLp.le a)
  have hwp : L^a = Real.exp ((a : ℝ)*t) := by
    rw [Real.exp_nat_mul, Real.exp_log hLp]
  have hbp : L^b = Real.exp ((b : ℝ)*t) := by
    rw [Real.exp_nat_mul, Real.exp_log hLp]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (le_div_iff₀ (pow_pos hLp b)).mpr
  calc
    _ ≤ (L^a)^(r+1)*L^b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hH _) (by positivity)
    _ = Real.exp (((r+1 : ℕ) : ℝ)*(a : ℝ)*t+(b : ℝ)*t) := by
      rw [hwp, hbp, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (L/2) := Real.exp_le_exp.mpr hexp
    _ = Real.sqrt N := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]
      congr 1
      dsimp [L]
      ring

theorem eventually_wheelBonferroni_divisor_range (a D b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ m d : ℕ,
      d ∈ (Nat.gcd m (wheelModulus a N)).divisors →
      ArithmeticFunction.cardDistinctFactors d ≤ wheelBonferroniOrder D N+1 →
      (d : ℝ) ≤ Real.sqrt N/(Real.log N)^b := by
  filter_upwards [eventually_wheelBonferroni_modulus_range a D b] with N hN
  intro m d hd hr
  have hb := (wheel_bonferroni_modulus_bound a N m d (wheelBonferroniOrder D N+1) hd hr).2
  exact (show (d : ℝ) ≤ ((max 1 ⌊wheelLimit a N⌋₊ : ℕ) : ℝ)^
    (wheelBonferroniOrder D N+1) by exact_mod_cast hb).trans hN

end GoldbachChowla
