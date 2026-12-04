import GoldbachChowla.Analytic.MoebiusDirichletBoundary
import Mathlib.Tactic

/-! Finite actual Moebius sums and identification of their limiting
constants from uniform right-half-plane truncation bounds. -/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology BigOperators

namespace GoldbachChowla

def moebiusDirichletPartial (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 N, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ σ

def moebiusLogDirichletPartial (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 N,
    (ArithmeticFunction.moebius n : ℝ) * Real.log n / (n : ℝ) ^ σ

def moebiusReciprocalPartial (N : ℕ) : ℝ := moebiusDirichletPartial 1 N

def moebiusLogMomentPartial (N : ℕ) : ℝ := moebiusLogDirichletPartial 1 N

def moebiusLogWeightedPartial (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 N,
    ((ArithmeticFunction.moebius n : ℝ) / n) * Real.log ((N : ℝ) / n)

theorem continuous_moebiusDirichletPartial (N : ℕ) :
    Continuous (fun σ : ℝ => moebiusDirichletPartial σ N) := by
  apply continuous_finsetSum
  intro n hn
  by_cases hn0 : n = 0
  · simpa [hn0] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  exact continuous_const.div (Real.continuous_const_rpow hnpos.ne')
    (fun σ => (Real.rpow_pos_of_pos hnpos σ).ne')

theorem continuous_moebiusLogDirichletPartial (N : ℕ) :
    Continuous (fun σ : ℝ => moebiusLogDirichletPartial σ N) := by
  apply continuous_finsetSum
  intro n hn
  by_cases hn0 : n = 0
  · simpa [hn0] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  exact continuous_const.div (Real.continuous_const_rpow hnpos.ne')
    (fun σ => (Real.rpow_pos_of_pos hnpos σ).ne')

theorem moebiusReciprocalPartial_bound_of_uniform_tail (N : ℕ) (B : ℝ)
    (hB : ∀ σ ∈ Ioc (1 : ℝ) 2,
      |(∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ σ) -
        moebiusDirichletPartial σ N| ≤ B) :
    |moebiusReciprocalPartial N| ≤ B := by
  have hf := (continuous_moebiusDirichletPartial N).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
  have hlim := (tendsto_moebius_real_dirichlet_right.sub hf).abs
  have hh : |(0 : ℝ) - moebiusDirichletPartial 1 N| ≤ B := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
      with σ hσ hσtwo
    exact hB σ ⟨hσ, hσtwo.le⟩
  simpa only [zero_sub, abs_neg, moebiusReciprocalPartial] using hh

theorem moebiusLogMomentPartial_bound_of_uniform_tail (N : ℕ) (B : ℝ)
    (hB : ∀ σ ∈ Ioc (1 : ℝ) 2,
      |(∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * Real.log n / (n : ℝ) ^ σ) -
        moebiusLogDirichletPartial σ N| ≤ B) :
    |moebiusLogMomentPartial N + 1| ≤ B := by
  have hf := (continuous_moebiusLogDirichletPartial N).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
  have hlim := (tendsto_moebius_log_real_dirichlet_right.sub hf).abs
  have hh : |(-1 : ℝ) - moebiusLogDirichletPartial 1 N| ≤ B := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
      with σ hσ hσtwo
    exact hB σ ⟨hσ, hσtwo.le⟩
  have heq : (-1 : ℝ) - moebiusLogDirichletPartial 1 N =
      -(moebiusLogDirichletPartial 1 N + 1) := by ring
  rw [heq, abs_neg] at hh
  exact hh

theorem moebiusLogWeightedPartial_eq (N : ℕ) (hN : 1 ≤ N) :
    moebiusLogWeightedPartial N =
      Real.log N * moebiusReciprocalPartial N - moebiusLogMomentPartial N := by
  unfold moebiusLogWeightedPartial moebiusReciprocalPartial moebiusLogMomentPartial
    moebiusDirichletPartial moebiusLogDirichletPartial
  simp only [Real.rpow_one]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  rw [Real.log_div hNne hnne]
  ring

end GoldbachChowla
