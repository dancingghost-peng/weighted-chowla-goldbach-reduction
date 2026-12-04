import GoldbachChowla.Basic.Parameters
import GoldbachChowla.Basic.EventuallyEven
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Elementary eventual bounds for the actual natural-number cutoff. The
exponent is fixed before the target tends to infinity. These statements do
not assume any distribution estimate or reflected core bound. -/

set_option autoImplicit false
noncomputable section
open Filter Asymptotics

namespace GoldbachChowla

theorem log_pos_of_three_le {N : ℕ} (hN : 3 ≤ N) : 0 < Real.log (N : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < N by omega)

theorem log_ne_zero_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    Real.log (N : ℝ) ≠ 0 := ne_of_gt (log_pos_of_three_le hN)

theorem cutoff_pos_of_two_le (c N : ℕ) (hN : 2 ≤ N) : 0 < cutoff c N := by
  unfold cutoff
  apply Nat.ceil_pos.mpr
  apply mul_pos
  · apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < N by omega)
  · apply pow_pos
    apply Real.log_pos
    exact_mod_cast (show 1 < N by omega)

theorem cutoff_ge_one_of_two_le (c N : ℕ) (hN : 2 ≤ N) : 1 ≤ cutoff c N :=
  cutoff_pos_of_two_le c N hN

/-- A real-prefix logarithmic domination, composed with the actual natural targets. -/
theorem eventually_log_pow_le_sqrt (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, (Real.log N) ^ c ≤ Real.sqrt N := by
  have hlo : (fun x : ℝ => Real.log x ^ (c : ℝ)) =o[atTop]
      (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (c : ℝ) (by norm_num)
  have hbound := hlo.eventuallyLE
  have hnat : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ) ^ (c : ℝ)‖ ≤ ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hbound
  filter_upwards [hnat] with N hN
  have hsqrt : ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ = Real.sqrt N := by
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.rpow_natCast, hsqrt, Real.norm_eq_abs] at hN
  exact (le_abs_self _).trans hN

/-- The ceiling causes no additive loss here: its upper comparison is an integer. -/
theorem eventually_cutoff_le_target (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, cutoff c N ≤ N := by
  filter_upwards [eventually_log_pow_le_sqrt c] with N hN
  unfold cutoff
  apply Nat.ceil_le.mpr
  calc
    Real.sqrt N * (Real.log N) ^ c ≤ Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _)
    _ = N := Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem eventuallyEven_of_atTop {P : ℕ → Prop}
    (h : ∀ᶠ N : ℕ in atTop, P N) : EventuallyEven P := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h
  exact ⟨N₀, fun N hN _ => hN₀ N hN⟩

theorem eventuallyEven_cutoff_le_target (c : ℕ) :
    EventuallyEven (fun N => cutoff c N ≤ N) :=
  eventuallyEven_of_atTop (eventually_cutoff_le_target c)

theorem eventuallyEven_cutoff_ge_one (c : ℕ) :
    EventuallyEven (fun N => 1 ≤ cutoff c N) := by
  exact ⟨2, fun N hN _ => cutoff_ge_one_of_two_le c N hN⟩

/-- A common threshold supplying all elementary finite-ledger preconditions. -/
theorem eventuallyEven_cutoff_preconditions (c : ℕ) :
    EventuallyEven (fun N =>
      3 ≤ N ∧ Real.log (N : ℝ) ≠ 0 ∧ 1 ≤ cutoff c N ∧ cutoff c N ≤ N) := by
  obtain ⟨N₀, hall⟩ := EventuallyEven.and (eventuallyEven_ge 3)
    (eventuallyEven_cutoff_le_target c)
  refine ⟨N₀, ?_⟩
  intro N hN he
  obtain ⟨hthree, hcut⟩ := hall N hN he
  exact ⟨hthree, log_ne_zero_of_three_le hthree,
    cutoff_ge_one_of_two_le c N (by omega), hcut⟩

end GoldbachChowla
