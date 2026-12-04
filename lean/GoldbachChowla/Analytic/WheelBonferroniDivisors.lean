import GoldbachChowla.Analytic.WheelBonferroni
import GoldbachChowla.Analytic.WheelLocal
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
/-! The finite Bonferroni inequalities for actual natural-number divisors,
Möbius values, and the actual wheel. No analytic distribution estimate is
assumed in these results. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem cardDistinctFactors_eq_primeFactors_card (n : ℕ) :
    ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

theorem moebius_eq_neg_one_pow_primeFactors_card {n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.moebius n = (-1 : ℤ) ^ n.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn,
    ← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn,
    cardDistinctFactors_eq_primeFactors_card]

/-- A truncated Möbius sum over the actual divisors of a natural number. -/
def divisorBonferroni (n r : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, if ArithmeticFunction.cardDistinctFactors d ≤ r then
    ArithmeticFunction.moebius d else 0

/-- For a squarefree integer, divisor truncation is exactly subset truncation
of its set of prime divisors. -/
theorem divisorBonferroni_eq_subset (n r : ℕ) (hn : Squarefree n) :
    divisorBonferroni n r = subsetBonferroni n.primeFactors r := by
  classical
  unfold divisorBonferroni subsetBonferroni
  apply Finset.sum_bij (fun d _ => d.primeFactors)
  · intro d hd
    exact Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne_zero)
  · intro a ha b hb hab
    have hsa : Squarefree a := hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hsb : Squarefree b := hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    calc
      a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsa).symm
      _ = ∏ p ∈ b.primeFactors, p := by rw [hab]
      _ = b := Nat.prod_primeFactors_of_squarefree hsb
  · intro t ht
    have ht' : t ⊆ n.primeFactors := Finset.mem_powerset.mp ht
    let d := ∏ p ∈ t, p
    have hdvd : d ∣ n := by
      rw [← Nat.prod_primeFactors_of_squarefree hn]
      apply Finset.prod_dvd_prod_of_subset
      exact ht'
    refine ⟨d, Nat.mem_divisors.mpr ⟨hdvd, hn.ne_zero⟩, ?_⟩
    exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht' hp))
  · intro d hd
    rw [cardDistinctFactors_eq_primeFactors_card,
      moebius_eq_neg_one_pow_primeFactors_card
        (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]

theorem divisorBonferroni_adjacent_of_squarefree (n r : ℕ)
    (hn : Squarefree n) (hr : Even r) :
    divisorBonferroni n (r + 1) ≤ (if n = 1 then (1 : ℤ) else 0) ∧
      (if n = 1 then (1 : ℤ) else 0) ≤ divisorBonferroni n r := by
  have h := subsetBonferroni_adjacent n.primeFactors r hr
  rw [← divisorBonferroni_eq_subset n (r + 1) hn,
    ← divisorBonferroni_eq_subset n r hn] at h
  simpa only [Nat.primeFactors_eq_empty, hn.ne_zero, false_or] using h

theorem squarefree_wheelModulus (a N : ℕ) : Squarefree (wheelModulus a N) := by
  unfold wheelModulus
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prime_of_mem_wheelPrimes a N p hp)
        (prime_of_mem_wheelPrimes a N q hq)).mpr hpq)
  · intro p hp
    exact (prime_of_mem_wheelPrimes a N p hp).squarefree

/-- Actual wheel primes dividing the integer being sieved. -/
def wheelDividingPrimes (a N m : ℕ) : Finset ℕ :=
  (wheelPrimes a N).filter (fun p => p ∣ m)

theorem wheelDividingPrimes_eq_gcd_primeFactors (a N m : ℕ) :
    wheelDividingPrimes a N m = (Nat.gcd m (wheelModulus a N)).primeFactors := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [wheelDividingPrimes, wheelModulus_primeFactors]
  · rw [Nat.primeFactors_gcd hm (wheelModulus_pos a N).ne', wheelModulus_primeFactors]
    ext p
    simp only [wheelDividingPrimes, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hp, hpm⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨prime_of_mem_wheelPrimes a N p hp, hpm, hm⟩, hp⟩
    · rintro ⟨hp, hpw⟩
      exact ⟨hpw, Nat.dvd_of_mem_primeFactors hp⟩

theorem wheelDivisorBonferroni_eq_subset (a N m r : ℕ) :
    divisorBonferroni (Nat.gcd m (wheelModulus a N)) r =
      subsetBonferroni (wheelDividingPrimes a N m) r := by
  rw [wheelDividingPrimes_eq_gcd_primeFactors]
  exact divisorBonferroni_eq_subset _ r
    ((squarefree_wheelModulus a N).squarefree_of_dvd (Nat.gcd_dvd_right _ _))

/-- The manuscript's adjacent finite inequalities, with its actual wheel,
actual gcd divisors, actual Möbius function and actual distinct-factor count.
It is valid even for `m = 0`, although only `m ≥ 1` is used in the manuscript. -/
theorem wheelDivisorBonferroni_adjacent (a N m r : ℕ) (hr : Even r) :
    divisorBonferroni (Nat.gcd m (wheelModulus a N)) (r + 1) ≤
        (if m.Coprime (wheelModulus a N) then (1 : ℤ) else 0) ∧
      (if m.Coprime (wheelModulus a N) then (1 : ℤ) else 0) ≤
        divisorBonferroni (Nat.gcd m (wheelModulus a N)) r := by
  have h := divisorBonferroni_adjacent_of_squarefree
    (Nat.gcd m (wheelModulus a N)) r
    ((squarefree_wheelModulus a N).squarefree_of_dvd (Nat.gcd_dvd_right _ _)) hr
  simpa only [Nat.coprime_iff_gcd_eq_one] using h

end GoldbachChowla
