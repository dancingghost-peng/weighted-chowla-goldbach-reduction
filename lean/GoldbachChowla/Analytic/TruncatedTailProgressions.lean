import GoldbachChowla.Analytic.TriangularTruncation
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.GCD.Basic

/-! Exact progression expansion of the retained square-divisor tail.
Only original divisibility hits convert the natural quotient logarithm
to a real quotient. The resulting unrestricted progression expressions
retain that real quotient, the full triangular window, and the actual
unit-support restriction. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def triangularProgressionSum (F : Source) (K N q d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ico 1 N).filter
      (fun n => K * d ≤ N - n ∧ q ∣ N - n),
    F N n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ))

theorem triangularProgressionSum_eq_reflected (F : Source) (K N q d : ℕ) :
    triangularProgressionSum F K N q d =
      ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ q ∣ m),
        F N (N - m) * Real.log ((m : ℝ) / (d : ℝ)) := by
  unfold triangularProgressionSum
  rw [Finset.sum_filter, sum_positive_reflection N, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Nat.sub_sub_self (Finset.mem_Ico.mp hm).2.le]

theorem squareTruncatedTail_inner_eq_progression_sums
    (F : Source) (K N B d : ℕ) (hd : 0 < d) :
    (∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
      F N (N - m) * squareMoebiusTruncation m B * Real.log ((m / d : ℕ) : ℝ)) =
      ∑ b ∈ Finset.Icc 1 B,
        muR b * triangularProgressionSum F K N ((b ^ 2).lcm d) d := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  calc
    _ = ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
        ∑ b ∈ (Finset.Icc 1 B).filter (fun b => b ^ 2 ∣ m),
          muR b * F N (N - m) * Real.log ((m : ℝ) / (d : ℝ)) := by
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨hmrange, _, hdm⟩ := Finset.mem_filter.mp hm
      have hmpos : 0 < m := (Finset.mem_Ico.mp hmrange).1
      rw [squareMoebiusTruncation_eq_range m B hmpos, Nat.cast_div hdm hdR,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
        ∑ b ∈ Finset.Icc 1 B,
          if b ^ 2 ∣ m then
            muR b * F N (N - m) * Real.log ((m : ℝ) / (d : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_filter]
    _ = ∑ b ∈ Finset.Icc 1 B,
        ∑ m ∈ (Finset.Ico 1 N).filter (fun m => K * d ≤ m ∧ d ∣ m),
          if b ^ 2 ∣ m then
            muR b * F N (N - m) * Real.log ((m : ℝ) / (d : ℝ)) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [triangularProgressionSum_eq_reflected, Finset.sum_filter,
        Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hcut : K * d ≤ m <;> by_cases hdm : d ∣ m <;> by_cases hbm : b ^ 2 ∣ m <;>
        simp [hcut, hdm, hbm, Nat.lcm_dvd_iff, mul_assoc]

theorem squareTruncatedTail_eq_progression_sums (F : Source) (K N B : ℕ) (_hK : 0 < K) :
    squareTruncatedTail F K N B =
      ∑ d ∈ Finset.Icc 1 ((N - 1) / K), muR d *
        ∑ b ∈ Finset.Icc 1 B,
          muR b * triangularProgressionSum F K N ((b ^ 2).lcm d) d := by
  unfold squareTruncatedTail
  apply Finset.sum_congr rfl
  intro d hd
  rw [squareTruncatedTail_inner_eq_progression_sums F K N B d (Finset.mem_Icc.mp hd).1]

theorem triangularProgressionSum_eq_zero_of_not_coprime
    (F : Source) (hF : UnitSupport F) (K N q d : ℕ) (hq : ¬ q.Coprime N) :
    triangularProgressionSum F K N q d = 0 := by
  unfold triangularProgressionSum
  apply Finset.sum_eq_zero
  intro n hn
  obtain ⟨hnrange, _, hqdiv⟩ := Finset.mem_filter.mp hn
  have hnN : n ≤ N := (Finset.mem_Ico.mp hnrange).2.le
  have hnunit : ¬ n.Coprime N := by
    intro hnunit
    have hsub : (N - n).Coprime N := (Nat.coprime_self_sub_left hnN).mpr hnunit
    exact hq (Nat.Coprime.of_dvd_left hqdiv hsub)
  rw [hF N n hnunit, zero_mul]

theorem triangularProgressionSum_lcm_eq_zero_of_not_coprime_product
    (F : Source) (hF : UnitSupport F) (K N b d : ℕ)
    (hbd : ¬ (b * d).Coprime N) :
    triangularProgressionSum F K N ((b ^ 2).lcm d) d = 0 := by
  apply triangularProgressionSum_eq_zero_of_not_coprime F hF
  intro hq
  have hbq : b ∣ (b ^ 2).lcm d :=
    (dvd_pow_self b (by decide : 2 ≠ 0)).trans (Nat.dvd_lcm_left (b ^ 2) d)
  have hdq : d ∣ (b ^ 2).lcm d := Nat.dvd_lcm_right (b ^ 2) d
  exact hbd (Nat.coprime_mul_iff_left.mpr
    ⟨Nat.Coprime.of_dvd_left hbq hq, Nat.Coprime.of_dvd_left hdq hq⟩)

theorem squareTruncatedTail_eq_unit_progression_sums
    (F : Source) (hF : UnitSupport F) (K N B : ℕ) (hK : 0 < K) :
    squareTruncatedTail F K N B =
      ∑ d ∈ Finset.Icc 1 ((N - 1) / K), muR d *
        ∑ b ∈ (Finset.Icc 1 B).filter (fun b => (b * d).Coprime N),
          muR b * triangularProgressionSum F K N ((b ^ 2).lcm d) d := by
  rw [squareTruncatedTail_eq_progression_sums F K N B hK]
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (fun t : ℝ => muR d * t)
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hbd : (b * d).Coprime N
  · simp only [if_pos hbd]
  · simp only [if_neg hbd]
    rw [triangularProgressionSum_lcm_eq_zero_of_not_coprime_product F hF K N b d hbd,
      mul_zero]

theorem triangularProgression_window_eq_Icc (K N d : ℕ) (hK : 0 < K) (hd : 0 < d) :
    (Finset.Ico 1 N).filter (fun n => K * d ≤ N - n) = Finset.Icc 1 (N - K * d) := by
  have hcutpos : 0 < K * d := Nat.mul_pos hK hd
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  omega

theorem triangularProgressionSum_eq_prefix
    (F : Source) (K N q d : ℕ) (hK : 0 < K) (hd : 0 < d) :
    triangularProgressionSum F K N q d =
      ∑ n ∈ (Finset.Icc 1 (N - K * d)).filter (fun n => q ∣ N - n),
        F N n * Real.log (((N - n : ℕ) : ℝ) / (d : ℝ)) := by
  have hset :
      (Finset.Ico 1 N).filter (fun n => K * d ≤ N - n ∧ q ∣ N - n) =
        ((Finset.Ico 1 N).filter (fun n => K * d ≤ N - n)).filter (fun n => q ∣ N - n) := by
    ext n
    simp only [Finset.mem_filter, and_assoc]
  unfold triangularProgressionSum
  rw [hset, triangularProgression_window_eq_Icc K N d hK hd]

end GoldbachChowla
