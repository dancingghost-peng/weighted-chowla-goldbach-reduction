import GoldbachChowla.Analytic.SingularSeriesPositive
import Mathlib.Data.Nat.Squarefree

/-! Exact local factors of the actual wheel. The prime-distribution estimate
for its prime mass is not a premise or a conclusion of these identities. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem prime_of_mem_wheelPrimes (a N p : ℕ) (hp : p ∈ wheelPrimes a N) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem wheelModulus_pos (a N : ℕ) : 0 < wheelModulus a N := by
  unfold wheelModulus
  exact Finset.prod_pos (fun p hp => (prime_of_mem_wheelPrimes a N p hp).pos)

theorem wheelModulus_primeFactors (a N : ℕ) :
    (wheelModulus a N).primeFactors = wheelPrimes a N := by
  exact Nat.primeFactors_prod (fun p hp => prime_of_mem_wheelPrimes a N p hp)

theorem wheelModulus_totient (a N : ℕ) :
    (wheelModulus a N).totient = ∏ p ∈ wheelPrimes a N, (p-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, wheelModulus_primeFactors]
  change (wheelModulus a N / wheelModulus a N) * _ = _
  rw [Nat.div_self (wheelModulus_pos a N), one_mul]

theorem wheelMultiplier_eq_prod (a N : ℕ) :
    wheelMultiplier a N = ∏ p ∈ wheelPrimes a N, (p : ℝ) / ((p : ℝ)-1) := by
  unfold wheelMultiplier
  rw [wheelModulus_totient]
  simp only [wheelModulus, Nat.cast_prod]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp1 : 1 ≤ p := (prime_of_mem_wheelPrimes a N p hp).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]

def wheelPrimeFactor (N p : ℕ) : ℝ :=
  if p ∣ N then (p : ℝ) / ((p : ℝ)-1)
  else 1 - 1 / (((p : ℝ)-1)^2)

theorem wheelLocalFactor_eq_prod (a N : ℕ) :
    wheelLocalFactor a N = ∏ p ∈ wheelPrimes a N, wheelPrimeFactor N p := by
  classical
  unfold wheelLocalFactor
  rw [wheelMultiplier_eq_prod, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast (prime_of_mem_wheelPrimes a N p hp).two_le
  have hp1 : (p : ℝ)-1 ≠ 0 := by linarith
  by_cases hd : p ∣ N
  · simp [wheelPrimeFactor, hd]
  · simp only [hd, not_false_eq_true, if_true, wheelPrimeFactor, if_false]
    field_simp
    ring

theorem wheelPrimeFactor_nonneg (N p : ℕ) (hp : p.Prime) :
    0 ≤ wheelPrimeFactor N p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold wheelPrimeFactor
  split
  · exact div_nonneg (Nat.cast_nonneg p) (by linarith)
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ (show 0 < ((p : ℝ)-1)^2 by nlinarith)).mpr
    nlinarith

theorem wheelPrimeFactor_pos_of_even (N p : ℕ) (hN : Even N) (hp : p.Prime) :
    0 < wheelPrimeFactor N p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold wheelPrimeFactor
  split_ifs with hd
  · exact div_pos (by exact_mod_cast hp.pos) (by linarith)
  · have hpne : p ≠ 2 := by
      intro heq
      subst p
      exact hd hN.two_dvd
    have hplt : 2 < p := by have h := hp.two_le; omega
    exact primeEulerFactor_pos ⟨p, hp, hplt⟩

theorem wheelLocalFactor_nonneg (a N : ℕ) : 0 ≤ wheelLocalFactor a N := by
  rw [wheelLocalFactor_eq_prod]
  exact Finset.prod_nonneg (fun p hp => wheelPrimeFactor_nonneg N p
    (prime_of_mem_wheelPrimes a N p hp))

theorem wheelLocalFactor_pos_of_even (a N : ℕ) (hN : Even N) :
    0 < wheelLocalFactor a N := by
  rw [wheelLocalFactor_eq_prod]
  exact Finset.prod_pos (fun p hp => wheelPrimeFactor_pos_of_even N p hN
    (prime_of_mem_wheelPrimes a N p hp))

theorem wheelLocalFactor_le_multiplier (a N : ℕ) :
    wheelLocalFactor a N ≤ wheelMultiplier a N := by
  have hprod : (∏ p ∈ (wheelPrimes a N).filter (fun p => ¬p ∣ N),
      (1 - 1/((p : ℝ)-1))) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (prime_of_mem_wheelPrimes a N p (Finset.mem_filter.mp hp).1).two_le
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (show 0 < (p : ℝ)-1 by linarith)).mpr
      linarith
    · intro p hp
      apply sub_le_self
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (prime_of_mem_wheelPrimes a N p (Finset.mem_filter.mp hp).1).two_le
      exact div_nonneg (by norm_num) (by linarith)
  exact (mul_le_mul_of_nonneg_left hprod (wheelMultiplier_nonneg a N)).trans_eq (mul_one _)

end GoldbachChowla
