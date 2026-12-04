import GoldbachChowla.Analytic.WheelPrimeEndpoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The logarithmic prime profile on the exact floor endpoints of the shell.
Its elementary normalization is independent of prime distribution. -/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set

namespace GoldbachChowla

def primeShellProfile (s : Shell) (N : ℕ) : ℝ :=
  ∫ t in (⌊s.left*N⌋₊ : ℝ)..(⌊s.right*N⌋₊ : ℝ), 1/Real.log t

theorem inv_log_intervalIntegrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1/Real.log t) volume a b := by
  apply intervalIntegral.intervalIntegrable_one_div
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ne_of_gt (Real.log_pos (ha.trans_le ht.1))
  · apply Real.continuousOn_log.mono
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]

theorem primeShellProfile_nonneg (s : Shell) (N : ℕ)
    (hl : 1 < (⌊s.left*N⌋₊ : ℝ)) : 0 ≤ primeShellProfile s N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hab : (⌊s.left*N⌋₊ : ℝ) ≤ (⌊s.right*N⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right s.left_lt_right.le hN)
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  exact div_nonneg zero_le_one (Real.log_pos (hl.trans_le ht.1)).le

theorem primeShellProfile_le (s : Shell) (N : ℕ) (c : ℝ)
    (hl : 1 < (⌊s.left*N⌋₊ : ℝ)) (hc : 0 < c)
    (hlog : c ≤ Real.log (⌊s.left*N⌋₊ : ℝ)) :
    primeShellProfile s N ≤ (shellLength s N+1)/c := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hab : (⌊s.left*N⌋₊ : ℝ) ≤ (⌊s.right*N⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right s.left_lt_right.le hN)
  have hint := inv_log_intervalIntegrable hl hab
  have hconst : IntervalIntegrable (fun _ : ℝ => 1/c) volume
      (⌊s.left*N⌋₊ : ℝ) (⌊s.right*N⌋₊ : ℝ) := intervalIntegrable_const
  have hu := intervalIntegral.integral_mono_on hab hint hconst
    (fun t ht => one_div_le_one_div_of_le hc
      (hlog.trans (Real.log_le_log (by linarith) ht.1)))
  have hR := Nat.floor_le (show 0 ≤ s.right*N by
    nlinarith [s.left_pos,s.left_lt_right])
  have hL := Nat.lt_floor_add_one (s.left*N)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hu
  apply hu.trans
  rw [mul_one_div]
  apply (div_le_div_iff_of_pos_right hc).mpr
  dsimp [shellLength]
  nlinarith

theorem eventually_primeShellProfile_normalization (s : Shell) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ primeShellProfile s N ∧
      Real.log N * primeShellProfile s N ≤ (1+ε)*shellLength s N := by
  let δ := ε/3
  let c := Real.log (s.left/2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hell : 0 < s.right-s.left := sub_pos.mpr s.left_lt_right
  have hleft : 0 < s.left/2 := div_pos s.left_pos (by norm_num)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually_ge_atTop (4/s.left),
    hcast.eventually_ge_atTop (1/(δ*(s.right-s.left))),
    hlog.eventually_ge_atTop (1-c),
    hlog.eventually_ge_atTop (-(1+δ)*c/δ)] with N hsize hlen hL hratio
  have hNr : (0 : ℝ) < N := lt_of_lt_of_le (div_pos (by norm_num) s.left_pos) hsize
  have hlarge : 4 ≤ s.left*N := by
    simpa only [mul_comm] using (div_le_iff₀ s.left_pos).mp hsize
  have hf := Nat.lt_floor_add_one (s.left*N)
  have hhalf : s.left/2*N ≤ (⌊s.left*N⌋₊ : ℝ) := by nlinarith
  have hfloor : 1 < (⌊s.left*N⌋₊ : ℝ) := by nlinarith
  have hc : 0 < Real.log (N : ℝ)+c := by linarith
  have hfloorlog : Real.log (N : ℝ)+c ≤ Real.log (⌊s.left*N⌋₊ : ℝ) := by
    have hh := Real.log_le_log (mul_pos hleft hNr) hhalf
    rw [Real.log_mul hleft.ne' hNr.ne'] at hh
    simpa only [c, add_comm] using hh
  have hprof := primeShellProfile_le s N (Real.log (N : ℝ)+c) hfloor hc hfloorlog
  have hpos := primeShellProfile_nonneg s N hfloor
  have hmass : (Real.log (N : ℝ)+c)*primeShellProfile s N ≤ shellLength s N+1 := by
    have h := (le_div_iff₀ hc).mp hprof
    simpa only [mul_comm] using h
  have hratio' : Real.log (N : ℝ) ≤ (1+δ)*(Real.log N+c) := by
    have h := (div_le_iff₀ hδ).mp hratio
    nlinarith
  have hlength : 1 ≤ δ*shellLength s N := by
    have h := (div_le_iff₀ (mul_pos hδ hell)).mp hlen
    dsimp [shellLength]
    nlinarith
  refine ⟨hpos,?_⟩
  calc
    _ ≤ ((1+δ)*(Real.log N+c))*primeShellProfile s N :=
      mul_le_mul_of_nonneg_right hratio' hpos
    _ = (1+δ)*((Real.log N+c)*primeShellProfile s N) := by ring
    _ ≤ (1+δ)*(shellLength s N+1) :=
      mul_le_mul_of_nonneg_left hmass (by linarith)
    _ ≤ (1+δ)*((1+δ)*shellLength s N) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      nlinarith
    _ ≤ _ := by
      have hlen0 : 0 ≤ shellLength s N :=
        (shellLength_pos s (by exact_mod_cast hNr)).le
      have hcoef : (1+δ)*(1+δ) ≤ 1+ε := by
        dsimp [δ]
        nlinarith
      nlinarith

end GoldbachChowla
