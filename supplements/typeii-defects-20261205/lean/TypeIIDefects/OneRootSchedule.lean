import TypeIIDefects.OneRootSieve
import Fractional.SieveLevelRough

/-! A fixed-power sieve schedule for the original rough source. The level is
chosen independently of the row coefficient and stays below the source's
roughness threshold. No averaged target or residual support is used. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla.TypeIIDefects
open GoldbachChowla.PublicSupplement.Fractional

def oneRootScheduleExponent (ε : ℝ) : ℝ := min ε (1/32)

def oneRootScale (ε : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ oneRootScheduleExponent ε

def oneRootLevel (ε : ℝ) (N : ℕ) : ℕ := affineSieveLevel N (oneRootScale ε N)

theorem oneRootScheduleExponent_pos (ε : ℝ) (hε : 0 < ε) :
    0 < oneRootScheduleExponent ε := by
  exact lt_min hε (by norm_num)

theorem oneRootLevel_schedule (s : Shell) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧
      1 ≤ oneRootLevel ε N ∧
      (oneRootScheduleExponent ε / 4) * Real.log N ≤ Real.log (oneRootLevel ε N) ∧
      Real.log (oneRootLevel ε N) ≤ Real.log N ∧
      (oneRootLevel ε N : ℝ)^16 ≤ s.left * N ∧
      ∀ H : ℕ, ε * Real.log N ≤ Real.log H →
        (oneRootLevel ε N : ℝ)^2 * (1+Real.log (oneRootLevel ε N))^10 ≤
          1024 * H / (Real.log N)^6 := by
  have hγ := oneRootScheduleExponent_pos ε hε
  have hγupper : oneRootScheduleExponent ε ≤ (1 : ℝ)/32 := min_le_right _ _
  have hγε : oneRootScheduleExponent ε ≤ ε := min_le_left _ _
  have hgap : oneRootScheduleExponent ε / 2 < (1 : ℝ)/16 := by linarith
  have hlogN : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sieveLevel_uniform_log_schedule hγ (by norm_num : (0 : ℝ)<1),
    affineSieveLevel_below_rough (α := (1 : ℝ)/16) (β := oneRootScheduleExponent ε)
      s.left_pos hgap,
    hlogN.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)]
    with N hmain hrough hL hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLp : 0 < Real.log (N : ℝ) := by linarith
  have hX : 0 < oneRootScale ε N := Real.rpow_pos_of_pos hNp _
  have hlogX : Real.log (oneRootScale ε N) = oneRootScheduleExponent ε * Real.log N := by
    exact Real.log_rpow hNp _
  obtain ⟨hR, hRlow, herrlog⟩ := hmain (oneRootScale ε N) hX hlogX.ge
  have hRup : Real.log (oneRootLevel ε N) ≤ Real.log N := by
    have hu := sieveLevel_log_upper (oneRootScale ε N) (Real.log N) hX hL hR
    rw [hlogX] at hu
    change Real.log (sieveLevelOf (oneRootScale ε N) (Real.log N)) ≤ _
    nlinarith
  have hRrough : (oneRootLevel ε N : ℝ) < (s.left * (N : ℝ))^((1 : ℝ)/16) :=
    hrough (oneRootScale ε N) hX hlogX.le
  have hbase : 0 ≤ s.left * (N : ℝ) := mul_nonneg s.left_pos.le hNp.le
  have hpower : ((s.left * (N : ℝ))^((1 : ℝ)/16))^16 = s.left * N := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (n := 16) hbase (by decide))
  have hcut : (oneRootLevel ε N : ℝ)^16 ≤ s.left * N := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (oneRootLevel ε N)) hRrough.le 16
    rwa [hpower] at hh
  refine ⟨by omega, hR, hRlow, hRup, hcut, ?_⟩
  intro H hHlow
  have hH : (0 : ℝ) < H := by
    by_contra hn
    have hz : H = 0 := by exact_mod_cast (le_antisymm (le_of_not_gt hn) (Nat.cast_nonneg H))
    simp only [hz, Nat.cast_zero, Real.log_zero] at hHlow
    exact (not_le_of_gt (mul_pos hε hLp)) hHlow
  have hXH : oneRootScale ε N ≤ H := by
    apply (Real.log_le_log_iff hX hH).mp
    rw [hlogX]
    exact (mul_le_mul_of_nonneg_right hγε hLp.le).trans hHlow
  have he := sieveLevel_error_budget (oneRootScale ε N) (Real.log N) hX.le hL hR hRup
  exact he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hXH (by norm_num)) (pow_nonneg hLp.le 6))

end GoldbachChowla.TypeIIDefects
