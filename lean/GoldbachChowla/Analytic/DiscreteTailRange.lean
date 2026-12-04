import GoldbachChowla.Analytic.ElementaryAsymptotics
import GoldbachChowla.Source.Bounds
import Mathlib.Tactic

/-! The actual source shell leaves a fixed positive distance from the
reflected endpoint. Its discrete complementary cutoff therefore remains
in the polynomial range required by the common-coefficient estimates. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace GoldbachChowla

theorem real_le_nat_quotient_of_mul_add_one_le (x : ℝ) (m k : ℕ)
    (hk : 0 < k) (hbound : (k : ℝ) * (x + 1) ≤ m) :
    x ≤ ((m / k : ℕ) : ℝ) := by
  have hdivisionNat : m < k * (m / k + 1) := by
    have hmod := Nat.mod_lt m hk
    have heq := Nat.mod_add_div m k
    nlinarith
  have hdivision : (m : ℝ) < (k : ℝ) * (((m / k : ℕ) : ℝ) + 1) := by
    exact_mod_cast hdivisionNat
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_contra hnot
  have hquot : ((m / k : ℕ) : ℝ) < x := lt_of_not_ge hnot
  have hmul : (k : ℝ) * (((m / k : ℕ) : ℝ) + 1) ≤ (k : ℝ) * (x + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hkpos.le
  linarith

theorem eventually_cutoff_mul_third_power_add_one_le (c : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      0 < cutoff c N ∧
        (cutoff c N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 3) + 1) ≤ δ * N := by
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hcast
  have ho := (isLittleO_log_rpow_rpow_atTop (c : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 6)).comp_tendsto hcast
  have hsmall := ho.def (show 0 < δ / 4 by positivity)
  filter_upwards [hsmall, hpower.eventually_ge_atTop (4 / δ),
    eventually_ge_atTop (3 : ℕ)] with N hs hbig hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogpow : 0 ≤ (Real.log (N : ℝ)) ^ c := by positivity
  have hroot : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg hNpos.le _
  have hs' : (Real.log (N : ℝ)) ^ c ≤ (δ / 4) * (N : ℝ) ^ ((1 : ℝ) / 6) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg hlogpow, abs_of_nonneg hroot] using hs
  have hsqrt : Real.sqrt N * (N : ℝ) ^ ((1 : ℝ) / 6) = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
    norm_num
  have hmain : Real.sqrt N * (Real.log (N : ℝ)) ^ c ≤
      (δ / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      _ ≤ Real.sqrt N * ((δ / 4) * (N : ℝ) ^ ((1 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm, hsqrt]
  have hone : 1 ≤ (δ / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      1 = (δ / 4) * (4 / δ) := by field_simp [hδ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hbig (by positivity)
  have hceil : (cutoff c N : ℝ) ≤ Real.sqrt N * (Real.log (N : ℝ)) ^ c + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Real.sqrt_nonneg _) hlogpow)).le
  have hcut : (cutoff c N : ℝ) ≤ (δ / 2) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    linarith
  have hthird : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hNone (by norm_num)
  refine ⟨cutoff_pos_of_two_le c N (by omega), ?_⟩
  calc
    _ ≤ ((δ / 2) * (N : ℝ) ^ ((2 : ℝ) / 3)) *
        (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
      mul_le_mul hcut (by linarith) (by positivity) (by positivity)
    _ = δ * ((N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
    _ = _ := by rw [← Real.rpow_add hNpos]; norm_num

theorem actualSource_complementary_cutoff_range (s : Shell) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Ico 1 N,
      actualSource s N n ≠ 0 →
        (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (((N - n) / cutoff c N : ℕ) : ℝ) ∧
          (N - n) / cutoff c N ≤ N := by
  have hδ : 0 < 1 - s.right := sub_pos.mpr s.right_lt_one
  filter_upwards [eventually_cutoff_mul_third_power_add_one_le c (1 - s.right) hδ]
    with N hN
  intro n hn hF
  have hnN : n ≤ N := (Finset.mem_Ico.mp hn).2.le
  have hmargin : (1 - s.right) * (N : ℝ) ≤ ((N - n : ℕ) : ℝ) := by
    have hright := (actualSource_support s N n hF).1.2
    rw [Nat.cast_sub hnN]
    nlinarith
  exact ⟨real_le_nat_quotient_of_mul_add_one_le ((N : ℝ) ^ ((1 : ℝ) / 3))
      (N - n) (cutoff c N) hN.1 (hN.2.trans hmargin),
    (Nat.div_le_self _ _).trans (Nat.sub_le N n)⟩

end GoldbachChowla
