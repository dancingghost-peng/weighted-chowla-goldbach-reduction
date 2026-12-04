import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-! Geometry of the actual retained common-coefficient cutoffs. The
cofactor cutoff is always the natural quotient `y/r`. -/

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace GoldbachChowla

def commonTruncation (B0 N : ℕ) : ℕ := Nat.ceil ((Real.log (N : ℝ)) ^ B0)

private theorem common_quotient_lower_of_polynomial (z : ℝ) (y r : ℕ)
    (hz : 2 ≤ z) (hr : 0 < r) (hrz : (r : ℝ) ≤ z)
    (hy : z ^ 4 ≤ (y : ℝ)) : z ^ 2 ≤ ((y / r : ℕ) : ℝ) := by
  have hdivisionNat : y < r * (y / r + 1) := by
    have hmod := Nat.mod_lt y hr
    have heq := Nat.mod_add_div y r
    nlinarith
  have hdivision : (y : ℝ) < (r : ℝ) * (((y / r : ℕ) : ℝ) + 1) := by
    exact_mod_cast hdivisionNat
  have hz0 : 0 ≤ z := by linarith
  have hpoly : z * (z ^ 2 + 1) ≤ z ^ 4 := by
    have hs : 0 ≤ (z - 2) * (z + 2) := mul_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ z ^ 2 * (z - 2) := mul_nonneg (sq_nonneg z) (by linarith)
    have hi : 0 ≤ z ^ 3 - z ^ 2 - 1 := by nlinarith
    have hh := mul_nonneg hz0 hi
    nlinarith
  by_contra hnot
  have hq : ((y / r : ℕ) : ℝ) < z ^ 2 := lt_of_not_ge hnot
  have hmul : (r : ℝ) * (((y / r : ℕ) : ℝ) + 1) ≤ z * (z ^ 2 + 1) :=
    mul_le_mul hrz (by linarith) (by positivity) hz0
  linarith

theorem commonCoefficient_gcd_range_pointwise (N B b r y : ℕ)
    (hz : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 12))
    (hBz : (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 12)) (hBN : B ≤ N)
    (hb : 1 ≤ b) (hbB : b ≤ B) (hrmem : r ∈ b.divisors)
    (hylow : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (y : ℝ)) (hyhigh : y ≤ N) :
    (((b * N : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≤ ((y / r : ℕ) : ℝ) ∧
      y / r ≤ b * N) := by
  let z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 12)
  have hrpos : 0 < r := Nat.pos_of_mem_divisors hrmem
  have hrb : r ≤ b := Nat.le_of_dvd hb (Nat.mem_divisors.mp hrmem).1
  have hrB : (r : ℝ) ≤ B := by exact_mod_cast hrb.trans hbB
  have hrz : (r : ℝ) ≤ z := hrB.trans hBz
  have hzfour : z ^ 4 = (N : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp only [z]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  have hquot : z ^ 2 ≤ ((y / r : ℕ) : ℝ) :=
    common_quotient_lower_of_polynomial z y r hz hrpos hrz (by rw [hzfour]; exact hylow)
  have hbN : b ≤ N := hbB.trans hBN
  have hprod : ((b * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc
      _ = (b : ℝ) * (N : ℝ) := Nat.cast_mul _ _
      _ ≤ (N : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hbN) (Nat.cast_nonneg N)
      _ = _ := by ring
  have hroot : ((b * N : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≤ z ^ 2 := by
    calc
      _ ≤ ((N : ℝ) ^ 2) ^ ((1 : ℝ) / 12) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hprod (by norm_num)
      _ = z ^ 2 := (Real.rpow_pow_comm (Nat.cast_nonneg N) ((1 : ℝ) / 12) 2).symm
  refine ⟨hroot.trans hquot, (Nat.div_le_self y r).trans (hyhigh.trans ?_)⟩
  have hm := Nat.mul_le_mul_left N hb
  simpa only [Nat.mul_one, Nat.mul_comm] using hm

theorem commonTruncation_eventually_le_twelfth_power (B0 : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ (N : ℝ) ^ ((1 : ℝ) / 12) ∧
        (commonTruncation B0 N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) ∧
          commonTruncation B0 N ≤ N := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 12)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hcast
  have ho := (isLittleO_log_rpow_rpow_atTop (B0 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 12)).comp_tendsto hcast
  have hsmall := ho.def (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hsmall, hz.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)]
    with N hs hzN hN
  have hpow0 : 0 ≤ (Real.log (N : ℝ)) ^ B0 := by positivity
  have hrpow0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hs' : (Real.log (N : ℝ)) ^ B0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 12) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg hpow0,
      abs_of_nonneg hrpow0] using hs
  have hceil : (commonTruncation B0 N : ℝ) ≤ (Real.log (N : ℝ)) ^ B0 + 1 :=
    (Nat.ceil_lt_add_one hpow0).le
  have htrunc : (commonTruncation B0 N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 12) := by
    linarith
  have hrootN : (N : ℝ) ^ ((1 : ℝ) / 12) ≤ N := by
    have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num : (1 : ℝ) / 12 ≤ 1)
  exact ⟨hzN, htrunc, by exact_mod_cast htrunc.trans hrootN⟩

theorem commonCoefficient_gcd_range (B0 : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ b r y : ℕ,
      1 ≤ b → b ≤ commonTruncation B0 N → r ∈ b.divisors →
      (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (y : ℝ) → y ≤ N →
        (((b * N : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≤ ((y / r : ℕ) : ℝ) ∧
          y / r ≤ b * N) := by
  filter_upwards [commonTruncation_eventually_le_twelfth_power B0] with N hN
  intro b r y hb hbB hr hylow hyhigh
  exact commonCoefficient_gcd_range_pointwise N (commonTruncation B0 N) b r y
    hN.1 hN.2.1 hN.2.2 hb hbB hr hylow hyhigh

end GoldbachChowla
