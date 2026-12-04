import GoldbachChowla.Source.SquareCorrectionCount
import GoldbachChowla.Source.Bounds
import GoldbachChowla.Analytic.DivisorSecondMoment

/-! Actual square-correction mass, paid by the genuine divisor-count
second moment and Cauchy's inequality. No distribution estimate is used. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

def squareCorrectionMass (s : Shell) (N : ℕ) : ℝ :=
  ∑ n ∈ squareCorrectionSet s N, |integerWeight n| * Real.log n

theorem squareCorrectionMass_nonneg (s : Shell) (N : ℕ) :
    0 ≤ squareCorrectionMass s N := by
  exact Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _)
    (Real.log_natCast_nonneg n))

theorem squareCorrection_divisor_sum_le (s : Shell) (N K : ℕ) (hKpos : 0 < K)
    (hK : (K : ℝ)^16 ≤ s.left*N) :
    (∑ n ∈ squareCorrectionSet s N, (n.divisors.card : ℝ)) ≤
      Real.sqrt ((2*(N : ℝ)/K)*((N : ℝ)*(1+Real.log N)^3)) := by
  let Q := squareCorrectionSet s N
  have hQ : Q ⊆ Finset.Icc 1 N := by
    intro n hn
    have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨h.1,h.2.le⟩
  have hm : (∑ n ∈ Q, (n.divisors.card : ℝ)^2) ≤
      (N : ℝ)*(1+Real.log N)^3 := by
    apply le_trans _ (divisorCount_second_moment N)
    exact Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => sq_nonneg _)
  have hc := squareCorrectionSet_card_le s N K hKpos hK
  have hcs : (∑ n ∈ Q, (n.divisors.card : ℝ))^2 ≤
      (Q.card : ℝ)*∑ n ∈ Q, (n.divisors.card : ℝ)^2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Q (fun _ => (1 : ℝ))
        (fun n => (n.divisors.card : ℝ))
  apply Real.le_sqrt_of_sq_le
  exact hcs.trans (mul_le_mul hc hm
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

theorem squareCorrectionMass_le (s : Shell) (N K : ℕ) (hKpos : 0 < K)
    (hK : (K : ℝ)^16 ≤ s.left*N) :
    squareCorrectionMass s N ≤ (16/5 : ℝ)*Real.log N *
      Real.sqrt ((2*(N : ℝ)/K)*((N : ℝ)*(1+Real.log N)^3)) := by
  have hnonneg : 0 ≤ (16/5 : ℝ)*Real.log N :=
    mul_nonneg (by norm_num) (Real.log_natCast_nonneg N)
  calc
    _ ≤ ((16/5 : ℝ)*Real.log N)*
        (∑ n ∈ squareCorrectionSet s N, (n.divisors.card : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hrange := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hrange.1
      have hlog : Real.log (n : ℝ) ≤ Real.log N :=
        Real.log_le_log hnpos (by exact_mod_cast hrange.2.le)
      calc
        _ ≤ ((n.divisors.card : ℝ)*(16/5 : ℝ))*Real.log n :=
          mul_le_mul_of_nonneg_right (integerWeight_abs_le n) (Real.log_natCast_nonneg n)
        _ ≤ ((n.divisors.card : ℝ)*(16/5 : ℝ))*Real.log N :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (squareCorrection_divisor_sum_le s N K hKpos hK) hnonneg

theorem squareCorrectionMass_le_of_card (s : Shell) (N : ℕ) (A : ℝ)
    (hcard : ((squareCorrectionSet s N).card : ℝ) ≤ A) :
    squareCorrectionMass s N ≤ (16/5 : ℝ)*Real.log N *
      Real.sqrt (A*((N : ℝ)*(1+Real.log N)^3)) := by
  let Q := squareCorrectionSet s N
  have hQ : Q ⊆ Finset.Icc 1 N := by
    intro n hn
    have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Icc.mpr ⟨h.1,h.2.le⟩
  have hm : (∑ n ∈ Q, (n.divisors.card : ℝ)^2) ≤
      (N : ℝ)*(1+Real.log N)^3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _ => sq_nonneg _)).trans
      (divisorCount_second_moment N)
  have hcs : (∑ n ∈ Q, (n.divisors.card : ℝ))^2 ≤
      (Q.card : ℝ)*∑ n ∈ Q, (n.divisors.card : ℝ)^2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Q (fun _ => (1 : ℝ))
        (fun n => (n.divisors.card : ℝ))
  have hs := Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul hcard hm
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hcard)))
  have hc : 0 ≤ (16/5 : ℝ)*Real.log N := by positivity
  calc
    _ ≤ ((16/5 : ℝ)*Real.log N)*(∑ n ∈ Q, (n.divisors.card : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hrange := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hrange.1
      have hlog : Real.log (n : ℝ) ≤ Real.log N :=
        Real.log_le_log hnpos (by exact_mod_cast hrange.2.le)
      calc
        _ ≤ ((n.divisors.card : ℝ)*(16/5 : ℝ))*Real.log n :=
          mul_le_mul_of_nonneg_right (integerWeight_abs_le n) (Real.log_natCast_nonneg n)
        _ ≤ ((n.divisors.card : ℝ)*(16/5 : ℝ))*Real.log N :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hc

end GoldbachChowla
