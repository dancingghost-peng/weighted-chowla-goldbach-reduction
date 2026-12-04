import GoldbachChowla.Analytic.TotientCoefficients
import GoldbachChowla.Reflection.Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! Exact finite rearrangement of the ordinary discrete tail main term.
The source mass here has no reflected Moebius factor.  The unrestricted
main term uses a real quotient inside the logarithm, and retains the
triangular boundary `K * d ≤ N - n`, including equality. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def plainMass (F : Source) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, F N n

def discreteTailMain (F : Source) (K N B : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 ((N - 1) / K), commonCoefficient N B d *
    ∑ n ∈ (Finset.Ico 1 N).filter (fun n => K * d ≤ N - n),
      F N n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ))

theorem commonCoefficient_log_real_quotient_sum
    (N B m y : ℕ) (hm : 0 < m) :
    (∑ d ∈ Finset.Icc 1 y, commonCoefficient N B d *
      Real.log ((m : ℝ) / (d : ℝ))) =
      Real.log (m : ℝ) * commonPartialMass N B y + commonPartialLog N B y := by
  unfold commonPartialMass commonPartialLog
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hdR : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)
  rw [Real.log_div hmR hdR]
  ring

theorem triangularPrefix_filter_eq (K N n : ℕ) (hK : 0 < K)
    (hn : n ∈ Finset.Ico 1 N) :
    (Finset.Icc 1 ((N - 1) / K)).filter (fun d => K * d ≤ N - n) =
      Finset.Icc 1 ((N - n) / K) := by
  have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hmN : N - n ≤ N - 1 := Nat.sub_le_sub_left hn1 N
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, _⟩, hcut⟩
    refine ⟨hd1, (Nat.le_div_iff_mul_le hK).mpr ?_⟩
    simpa only [Nat.mul_comm] using hcut
  · rintro ⟨hd1, hdy⟩
    refine ⟨⟨hd1, hdy.trans (Nat.div_le_div_right hmN)⟩, ?_⟩
    have hcut := (Nat.le_div_iff_mul_le hK).mp hdy
    simpa only [Nat.mul_comm] using hcut

theorem discreteTailMain_eq_partial_sums (F : Source) (K N B : ℕ) (hK : 0 < K) :
    discreteTailMain F K N B =
      ∑ n ∈ Finset.Ico 1 N, F N n *
        (Real.log ((N - n : ℕ) : ℝ) * commonPartialMass N B ((N - n) / K) +
          commonPartialLog N B ((N - n) / K)) := by
  unfold discreteTailMain
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hm : 0 < N - n := Nat.sub_pos_of_lt (Finset.mem_Ico.mp hn).2
  calc
    (∑ d ∈ Finset.Icc 1 ((N - 1) / K), commonCoefficient N B d *
        (if K * d ≤ N - n then
          F N n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) else 0)) =
        F N n * ∑ d ∈ (Finset.Icc 1 ((N - 1) / K)).filter
          (fun d => K * d ≤ N - n),
          commonCoefficient N B d * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hcut : K * d ≤ N - n
      · simp only [if_pos hcut]
        ring
      · simp only [if_neg hcut, mul_zero]
    _ = F N n * ∑ d ∈ Finset.Icc 1 ((N - n) / K),
          commonCoefficient N B d * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) := by
      rw [triangularPrefix_filter_eq K N n hK hn]
    _ = _ := by rw [commonCoefficient_log_real_quotient_sum N B (N - n) ((N - n) / K) hm]

end GoldbachChowla
