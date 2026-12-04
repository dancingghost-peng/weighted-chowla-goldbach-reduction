import GoldbachChowla.Analytic.FiniteAbel
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The literal triangular logarithmic weight costs at most log N in
the finite prefix discrepancy. No endpoint atom or additive error is
discarded when K*d is an integer. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem abs_triangular_log_weighted_sum_le (a : ℕ → ℝ) (K N d : ℕ) (E : ℝ)
    (hK : 0 < K) (hd : 0 < d) (hcut : K * d < N)
    (hpref : ∀ y ≤ N, |∑ n ∈ Finset.Icc 1 y, a n| ≤ E) :
    |∑ n ∈ Finset.Icc 1 (N - K * d),
      a n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ))| ≤ E * Real.log N := by
  let Y : ℕ := N - K * d
  let w : ℕ → ℝ := fun n => max 0 (Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)))
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hKd : d ≤ K * d := by
    have h := Nat.mul_le_mul_right d hK
    simpa only [Nat.one_mul] using h
  have hNtwo : 2 ≤ N := by omega
  have hwindow (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) : d ≤ N - n := by
    obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hn
    change n ≤ N - K * d at hnY
    omega
  have hlog0 (n : ℕ) (hn : n ∈ Finset.Icc 1 Y) :
      0 ≤ Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hdpos).mpr
    simpa only [one_mul] using (Nat.cast_le.mpr (hwindow n hn) : (d : ℝ) ≤ (N - n : ℕ))
  have hw : AntitoneOn w (Set.Icc 1 Y) := by
    intro i hi j hj hij
    apply max_le_max le_rfl
    have hjwindow := hwindow j (Finset.mem_Icc.mpr hj)
    have hjpos : (0 : ℝ) < (N - j : ℕ) := by
      exact_mod_cast hd.trans_le hjwindow
    apply Real.log_le_log (div_pos hjpos hdpos)
    apply div_le_div_of_nonneg_right _ hdpos.le
    exact_mod_cast Nat.sub_le_sub_left hij N
  have hw0 : ∀ n, 0 ≤ w n := fun _ => le_max_left _ _
  have hE : 0 ≤ E := by simpa using hpref 0 (Nat.zero_le N)
  have hw1 : w 1 ≤ Real.log N := by
    dsimp only [w]
    apply max_le (Real.log_natCast_nonneg N)
    have hmpos : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (show 0 < N - 1 by omega)
    have hlogm : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log N :=
      Real.log_le_log hmpos (by exact_mod_cast Nat.sub_le N 1)
    rw [Real.log_div hmpos.ne' hdpos.ne']
    linarith [Real.log_natCast_nonneg d]
  have heq :
      (∑ n ∈ Finset.Icc 1 Y, a n * w n) =
        ∑ n ∈ Finset.Icc 1 Y, a n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [show w n = Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) by
      exact max_eq_right (hlog0 n hn)]
  have habs := abs_sum_Icc_mul_le_of_abs_prefix_le a w Y E
    (fun y hy => hpref y (hy.trans (Nat.sub_le N (K * d)))) hw0 hw
  change |∑ n ∈ Finset.Icc 1 Y,
    a n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ))| ≤ E * Real.log N
  rw [← heq]
  exact habs.trans (mul_le_mul_of_nonneg_left hw1 hE)

end GoldbachChowla
