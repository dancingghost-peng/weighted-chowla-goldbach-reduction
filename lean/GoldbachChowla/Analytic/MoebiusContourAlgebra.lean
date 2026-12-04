import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Pointwise algebra for the height and smoothing scales in a zeta
reciprocal contour estimate. No arithmetic estimate is assumed here. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

def moebiusContourScale (X : ℝ) : ℝ :=
  (Real.log X) ^ ((1 : ℝ) / 10)

def moebiusContourHeight (c X : ℝ) : ℝ :=
  Real.exp (c * moebiusContourScale X)

def moebiusContourEpsilon (c X : ℝ) : ℝ :=
  Real.exp (-(c / 2) * moebiusContourScale X)

def moebiusContourError (A eps T X : ℝ) : ℝ :=
  X * Real.log X / (eps * T) +
    X * (1 + Real.log T) ^ 10 / (eps * T ^ 2) +
    X ^ (1 - A / (Real.log T) ^ 9) * T * (1 + Real.log T) ^ 10 / eps

/-- The three contour-error terms are bounded at the balanced exponential
height and smoothing scales, before any eventual limiting argument. -/
theorem moebiusContourError_le_exp_bound (A c X : ℝ)
    (hc : 0 < c) (hcone : c ≤ 1) (hA : 4 * c ^ 10 ≤ A)
    (hX : 1 < X) (hz : 1 ≤ moebiusContourScale X) :
    moebiusContourError A (moebiusContourEpsilon c X) (moebiusContourHeight c X) X ≤
      2049 * X * (moebiusContourScale X) ^ 10 *
        Real.exp (-(c / 2) * moebiusContourScale X) := by
  let z := moebiusContourScale X
  have hz1 : 1 ≤ z := hz
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hX0 : 0 < X := lt_trans zero_lt_one hX
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hzpow : z ^ 10 = Real.log X := by
    dsimp only [z, moebiusContourScale]
    convert Real.rpow_inv_natCast_pow (n := 10) hlog.le (by norm_num) using 1 <;>
      norm_num
  have hc9 : 0 < c ^ 9 := pow_pos hc _
  have hcoef : 4 * c ≤ A / c ^ 9 := by
    apply (le_div_iff₀ hc9).mpr
    calc
      4 * c * c ^ 9 = 4 * c ^ 10 := by ring
      _ ≤ A := hA
  have hpoly : (1 + c * z) ^ 10 ≤ 1024 * z ^ 10 := by
    have haff : 1 + c * z ≤ 2 * z := by
      nlinarith [mul_le_mul_of_nonneg_right hcone hz0.le]
    calc
      _ ≤ (2 * z) ^ 10 := by gcongr
      _ = _ := by norm_num [mul_pow]
  have hepsT : Real.exp (-(c / 2) * z) * Real.exp (c * z) =
      Real.exp ((c / 2) * z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hepsT2 : Real.exp (-(c / 2) * z) * (Real.exp (c * z)) ^ 2 =
      Real.exp ((3 * c / 2) * z) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hrpow : X ^ (1 - A / (c * z) ^ 9) =
      X * Real.exp (-(A / c ^ 9) * z) := by
    calc
      _ = Real.exp (Real.log X * (1 - A / (c * z) ^ 9)) :=
        Real.rpow_def_of_pos hX0 _
      _ = Real.exp (Real.log X + (-(A / c ^ 9) * z)) := by
        congr 1
        rw [← hzpow]
        field_simp [hc.ne', hz0.ne']
        <;> ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hX0]
  have hfirst : X * Real.log X /
      (Real.exp (-(c / 2) * z) * Real.exp (c * z)) =
      X * z ^ 10 * Real.exp (-(c / 2) * z) := by
    rw [hepsT, ← hzpow, div_eq_mul_inv, ← Real.exp_neg]
    simp only [neg_mul]
  have hsecond : X * (1 + c * z) ^ 10 /
      (Real.exp (-(c / 2) * z) * (Real.exp (c * z)) ^ 2) ≤
      1024 * (X * z ^ 10 * Real.exp (-(c / 2) * z)) := by
    rw [hepsT2, div_eq_mul_inv, ← Real.exp_neg]
    have he : Real.exp (-((3 * c / 2) * z)) ≤ Real.exp (-(c / 2) * z) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      _ ≤ X * (1 + c * z) ^ 10 * Real.exp (-(c / 2) * z) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ X * (1024 * z ^ 10) * Real.exp (-(c / 2) * z) := by gcongr
      _ = _ := by ring
  have hexpThird : Real.exp (-(A / c ^ 9) * z) * Real.exp (c * z) /
      Real.exp (-(c / 2) * z) =
      Real.exp ((3 * c / 2 - A / c ^ 9) * z) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  have hthird : X ^ (1 - A / (c * z) ^ 9) * Real.exp (c * z) *
      (1 + c * z) ^ 10 / Real.exp (-(c / 2) * z) ≤
      1024 * (X * z ^ 10 * Real.exp (-(c / 2) * z)) := by
    have he : Real.exp ((3 * c / 2 - A / c ^ 9) * z) ≤
        Real.exp (-(c / 2) * z) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      _ = X * (1 + c * z) ^ 10 *
          (Real.exp (-(A / c ^ 9) * z) * Real.exp (c * z) /
            Real.exp (-(c / 2) * z)) := by rw [hrpow]; ring
      _ = X * (1 + c * z) ^ 10 *
          Real.exp ((3 * c / 2 - A / c ^ 9) * z) := by rw [hexpThird]
      _ ≤ X * (1 + c * z) ^ 10 * Real.exp (-(c / 2) * z) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ X * (1024 * z ^ 10) * Real.exp (-(c / 2) * z) := by gcongr
      _ = _ := by ring
  change X * Real.log X / (Real.exp (-(c / 2) * z) * Real.exp (c * z)) +
    X * (1 + Real.log (Real.exp (c * z))) ^ 10 /
      (Real.exp (-(c / 2) * z) * (Real.exp (c * z)) ^ 2) +
    X ^ (1 - A / (Real.log (Real.exp (c * z))) ^ 9) * Real.exp (c * z) *
      (1 + Real.log (Real.exp (c * z))) ^ 10 / Real.exp (-(c / 2) * z) ≤
    2049 * X * z ^ 10 * Real.exp (-(c / 2) * z)
  rw [Real.log_exp, hfirst]
  linarith [hsecond, hthird]

end GoldbachChowla
