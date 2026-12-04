import GoldbachChowla.Source.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.List

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

/-- This is an explicit arithmetic predicate, not an asserted property of
every nonzero actual-source term. -/
def AllPrimeFactorsRough (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → n ≤ p^16

theorem rough_threshold_iff_log (p n : ℕ) (hp : 0 < p) (hn : 1 < n) :
    n ≤ p^16 ↔ (1/16 : ℝ) ≤ Real.log (p : ℝ) / Real.log (n : ℝ) := by
  simpa only [not_lt] using not_congr (small_threshold_iff_log p n hp hn)

theorem squarefree_of_rough_of_no_large_square (n : ℕ)
    (hrough : AllPrimeFactorsRough n) (hQ : ¬ largeSquareCorrection n) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hpd : p ∣ n := (dvd_mul_right p p).trans hsq
  exact hQ ⟨p, hp, hrough p hp hpd, by simpa only [pow_two] using hsq⟩

theorem logVector_coordinate_ge_of_rough (n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) :
    ∀ v ∈ logVector n n, (1/16 : ℝ) ≤ v := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  have hprime := Nat.prime_of_mem_primeFactorsList hp
  exact (rough_threshold_iff_log p n hprime.pos hn).1
    (hrough p hprime (Nat.dvd_of_mem_primeFactorsList hp))

theorem primeFactorsList_length_le_sixteen_of_rough (n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) : n.primeFactorsList.length ≤ 16 := by
  have hs := List.sum_le_sum
    (l := logVector n n) (f := fun _ : ℝ => (1/16 : ℝ)) (g := fun v : ℝ => v)
    (logVector_coordinate_ge_of_rough n hn hrough)
  have hs' : ((logVector n n).length : ℝ) * (1/16 : ℝ) ≤ (logVector n n).sum := by
    simpa [List.map_const', List.sum_replicate, nsmul_eq_mul] using hs
  rw [logVector_self_sum hn, logVector_length] at hs'
  have hlen : (n.primeFactorsList.length : ℝ) ≤ 16 := by linarith
  exact_mod_cast hlen

theorem divisors_card_eq_two_pow_of_squarefree (n : ℕ) (hsq : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactorsList.length := by
  rw [Nat.card_divisors hsq.ne_zero]
  calc
    (∏ p ∈ n.primeFactors, (n.factorization p + 1)) = ∏ _p ∈ n.primeFactors, 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hsq
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = 2 ^ n.primeFactors.card := by simp
    _ = 2 ^ n.primeFactorsList.length := by
      rw [← Nat.toFinset_factors n, List.toFinset_card_of_nodup hsq.nodup_primeFactorsList]

theorem divisors_card_le_two_pow_sixteen_of_rough (n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) (hQ : ¬ largeSquareCorrection n) :
    n.divisors.card ≤ 2^16 := by
  rw [divisors_card_eq_two_pow_of_squarefree n
    (squarefree_of_rough_of_no_large_square n hrough hQ)]
  exact Nat.pow_le_pow_right Nat.zero_lt_two
    (primeFactorsList_length_le_sixteen_of_rough n hn hrough)

theorem integerWeight_abs_le_uniform_of_rough (n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) (hQ : ¬ largeSquareCorrection n) :
    |integerWeight n| ≤ (16/5 : ℝ) * 2^16 := by
  have hc : (n.divisors.card : ℝ) ≤ (2 : ℝ)^16 := by
    exact_mod_cast divisors_card_le_two_pow_sixteen_of_rough n hn hrough hQ
  calc
    _ ≤ (n.divisors.card : ℝ) * (16/5 : ℝ) := integerWeight_abs_le n
    _ ≤ (2 : ℝ)^16 * (16/5 : ℝ) := mul_le_mul_of_nonneg_right hc (by norm_num)
    _ = _ := by ring

theorem actualSource_abs_le_uniform_of_rough (s : Shell) (N n : ℕ) (hn : 1 < n)
    (hrough : AllPrimeFactorsRough n) (hQ : ¬ largeSquareCorrection n) :
    |actualSource s N n| ≤ Real.log n * ((16/5 : ℝ) * 2^16) := by
  unfold actualSource
  split
  · rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (integerWeight_abs_le_uniform_of_rough n hn hrough hQ)
      (Real.log_natCast_nonneg n)
  · simpa using mul_nonneg (Real.log_natCast_nonneg n)
      (show (0 : ℝ) ≤ (16/5) * 2^16 by norm_num)

theorem smallPart_eq_one_of_rough (n d : ℕ) (hd : d ∣ n)
    (hrough : AllPrimeFactorsRough n) : smallPart n d = 1 := by
  have hf : d.primeFactorsList.filter (fun p => decide (p^16 < n)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactorsList hp
    have hnle := hrough p hp' ((Nat.dvd_of_mem_primeFactorsList hp).trans hd)
    simpa using (not_lt.mpr hnle)
  simp [smallPart, hf]

theorem roughPart_eq_self_of_rough (n d : ℕ) (hd : d ∣ n) (hd0 : d ≠ 0)
    (hrough : AllPrimeFactorsRough n) : roughPart n d = d := by
  have h := smallPart_mul_roughPart n d hd0
  simpa [smallPart_eq_one_of_rough n d hd hrough] using h

theorem integerDivisorWeight_of_rough (n d : ℕ) (hd : d ∣ n) (hd0 : d ≠ 0)
    (hrough : AllPrimeFactorsRough n) :
    integerDivisorWeight n d =
      if d^24 ≤ n^11 then explicitWeight (logVector d n) else 0 := by
  simp [integerDivisorWeight, smallPart_eq_one_of_rough n d hd hrough,
    roughPart_eq_self_of_rough n d hd hd0 hrough, muR]

end GoldbachChowla
