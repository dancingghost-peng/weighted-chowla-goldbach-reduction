import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import GoldbachChowla.Analytic.SquareExpansion
import Mathlib.Tactic

/-!
# Finite Selberg algebra for the fractional upper sieve

This file reuses Mathlib's actual `BoundingSieve` and its exact
lambda-square diagonalisation.  It proves finite weighted Cauchy and
the cutoff-restricted lower bound on the quadratic form.  No estimate
for the actual Goldbach sequence or for an infinite Euler product is
assumed or asserted here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

open Finset Nat ArithmeticFunction BoundingSieve

/-- The exact divisor-zeta transform used in Mathlib's diagonalisation. -/
def selbergTransform (s : BoundingSieve) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if r ∣ d then s.nu d * w d else 0

/-- Squarefree sieve divisors retained below the finite cutoff. -/
def levelDivisors (s : BoundingSieve) (R : ℕ) : Finset ℕ :=
  s.prodPrimes.divisors.filter (fun d => d ≤ R)

/-- The finite Selberg denominator, before any asymptotic evaluation. -/
def finiteDenominator (s : BoundingSieve) (R : ℕ) : ℝ :=
  ∑ d ∈ levelDivisors s R, s.selbergTerms d

/-- Exact quadratic diagonalisation, not an asymptotic sieve estimate. -/
theorem selberg_exact_diagonal (s : BoundingSieve) (w : ℕ → ℝ) :
    s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ r ∈ s.prodPrimes.divisors,
        (s.selbergTerms r)⁻¹ * (selbergTransform s w r) ^ 2 := by
  exact BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq (s := s) w

/-- Finite Engel/Cauchy with signed coefficients of square one. -/
theorem finite_diagonal_cauchy {ι : Type*} (I : Finset ι)
    (c y v : ι → ℝ) (hv : ∀ i ∈ I, 0 < v i)
    (hc : ∀ i ∈ I, c i ^ 2 = 1)
    (hnorm : ∑ i ∈ I, c i * y i = 1) :
    1 / (∑ i ∈ I, v i) ≤ ∑ i ∈ I, y i ^ 2 / v i := by
  have h := Finset.sq_sum_div_le_sum_sq_div I (fun i => c i * y i) hv
  rw [hnorm, one_pow] at h
  have hright : (∑ i ∈ I, (c i * y i) ^ 2 / v i) =
      ∑ i ∈ I, y i ^ 2 / v i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, hc i hi, one_mul]
  rwa [hright] at h

/-- The zeta transform vanishes past a support cutoff. -/
theorem selbergTransform_eq_zero_above (s : BoundingSieve) (w : ℕ → ℝ)
    (R r : ℕ) (hw : ∀ d : ℕ, R < d → w d = 0) (hr : R < r) :
    selbergTransform s w r = 0 := by
  unfold selbergTransform
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hrd : r ∣ d
  · rw [ite_eq_left hrd]
    have hrdle : r ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hrd
    rw [hw d (hr.trans_le hrdle), mul_zero]
  · simp [hrd]

/-- Finite Mobius inversion at one: no normalisation hypothesis is
hidden in the transform. -/
theorem selbergTransform_mobius_normalization (s : BoundingSieve) (w : ℕ → ℝ) :
    (∑ r ∈ s.prodPrimes.divisors, muR r * selbergTransform s w r) = w 1 := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        (s.nu d * w d) *
          (∑ r ∈ s.prodPrimes.divisors, if r ∣ d then muR r else 0) := by
      simp_rw [selbergTransform, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro r hr
      split_ifs <;> ring
    _ = ∑ d ∈ s.prodPrimes.divisors,
        (s.nu d * w d) * (if d = 1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      congr 1
      rw [← Finset.sum_filter,
        Nat.divisors_filter_dvd_of_dvd (BoundingSieve.prodPrimes_ne_zero (s := s))
          (Nat.dvd_of_mem_divisors hd),
        sum_muR_divisors_indicator]
    _ = w 1 := by
      have h1 : 1 ∈ s.prodPrimes.divisors :=
        Nat.one_mem_divisors.mpr (BoundingSieve.prodPrimes_ne_zero (s := s))
      simp [mul_ite, h1, s.nu_mult.map_one]

/-- Normalisation after deleting the provably zero transform terms. -/
theorem selbergTransform_level_normalization (s : BoundingSieve) (w : ℕ → ℝ)
    (R : ℕ) (hw : ∀ d : ℕ, R < d → w d = 0) (hw1 : w 1 = 1) :
    (∑ r ∈ levelDivisors s R, muR r * selbergTransform s w r) = 1 := by
  have hfull := selbergTransform_mobius_normalization s w
  rw [hw1] at hfull
  calc
    _ = ∑ r ∈ s.prodPrimes.divisors, muR r * selbergTransform s w r := by
      unfold levelDivisors
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hle : r ≤ R
      · simp [hle]
      · simp [hle, selbergTransform_eq_zero_above s w R r hw (Nat.lt_of_not_ge hle)]
    _ = 1 := hfull

/-- The exact diagonal form can itself be restricted to the cutoff. -/
theorem selberg_exact_level_diagonal (s : BoundingSieve) (w : ℕ → ℝ)
    (R : ℕ) (hw : ∀ d : ℕ, R < d → w d = 0) :
    s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ r ∈ levelDivisors s R, (selbergTransform s w r) ^ 2 / s.selbergTerms r := by
  rw [selberg_exact_diagonal]
  unfold levelDivisors
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hle : r ≤ R
  · simp [hle, div_eq_mul_inv, mul_comm]
  · simp [hle, selbergTransform_eq_zero_above s w R r hw (Nat.lt_of_not_ge hle)]

/-- The genuine finite Cauchy lower bound for the Mathlib sieve main
quadratic form.  This is a minimisation lower bound, not yet an upper
sieve with an explicit attaining lambda weight. -/
theorem finite_selberg_main_lower (s : BoundingSieve) (w : ℕ → ℝ)
    (R : ℕ) (hw : ∀ d : ℕ, R < d → w d = 0) (hw1 : w 1 = 1) :
    1 / finiteDenominator s R ≤ s.mainSum (BoundingSieve.lambdaSquared w) := by
  rw [selberg_exact_level_diagonal s w R hw]
  apply finite_diagonal_cauchy (levelDivisors s R) muR (selbergTransform s w)
    (fun r => s.selbergTerms r)
  · intro r hr
    exact BoundingSieve.selbergTerms_pos (s := s)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1)
  · intro r hr
    have hsf := BoundingSieve.squarefree_of_mem_divisors_prodPrimes (s := s)
      (Finset.mem_filter.mp hr).1
    unfold muR
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
  · exact selbergTransform_level_normalization s w R hw hw1

/-- Mathlib's finite upper sieve applied to arbitrary normalised square
weights.  No estimate for the remainder or for the main sum is assumed. -/
theorem finite_lambda_squared_upper (s : BoundingSieve) (w : ℕ → ℝ)
    (hw1 : w 1 = 1) :
    s.siftedSum ≤ s.totalMass * s.mainSum (BoundingSieve.lambdaSquared w) +
      s.errSum (BoundingSieve.lambdaSquared w) := by
  exact BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s) _
    (BoundingSieve.upperMoebius_lambdaSquared w hw1)

theorem finiteDenominator_pos (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    0 < finiteDenominator s R := by
  unfold finiteDenominator
  apply Finset.sum_pos'
  · intro d hd
    exact (BoundingSieve.selbergTerms_pos (s := s)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)).le
  · refine ⟨1, ?_, ?_⟩
    · simp [levelDivisors, Nat.one_mem_divisors.mpr
        (BoundingSieve.prodPrimes_ne_zero (s := s)), hR]
    · exact BoundingSieve.selbergTerms_pos (s := s) (one_dvd _)

/-- The nonnegative coprime cofactor sum in the classical candidate
weight. It is literally a sub-sum of the finite denominator. -/
def candidatePartial (s : BoundingSieve) (R d : ℕ) : ℝ :=
  ∑ k ∈ (levelDivisors s R).filter (fun k => k.Coprime d ∧ k * d ≤ R),
    s.selbergTerms k

theorem candidatePartial_nonneg (s : BoundingSieve) (R d : ℕ) :
    0 ≤ candidatePartial s R d := by
  apply Finset.sum_nonneg
  intro k hk
  exact (BoundingSieve.selbergTerms_pos (s := s)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1)).le

theorem candidatePartial_le (s : BoundingSieve) (R d : ℕ) :
    candidatePartial s R d ≤ finiteDenominator s R := by
  unfold candidatePartial finiteDenominator
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k hk
  split_ifs
  · exact le_rfl
  · exact (BoundingSieve.selbergTerms_pos (s := s)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1)).le

theorem candidatePartial_one (s : BoundingSieve) (R : ℕ) :
    candidatePartial s R 1 = finiteDenominator s R := by
  unfold candidatePartial finiteDenominator
  congr 1
  apply Finset.filter_eq_self.mpr
  intro k hk
  exact ⟨Nat.coprime_one_right k, by simpa using (Finset.mem_filter.mp hk).2⟩

/-- Explicit classical candidate lambda weights. The support,
normalisation and absolute bound below are proved independently of
any assertion that this candidate attains the quadratic minimum. -/
def candidateLambda (s : BoundingSieve) (R d : ℕ) : ℝ :=
  if d ∈ levelDivisors s R then
    muR d * (∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹) *
      (candidatePartial s R d / finiteDenominator s R)
  else 0

theorem candidateLambda_eq_zero_above (s : BoundingSieve) (R d : ℕ)
    (hd : R < d) : candidateLambda s R d = 0 := by
  simp [candidateLambda, levelDivisors, Nat.not_le.mpr hd]

theorem candidateLambda_one (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    candidateLambda s R 1 = 1 := by
  have h1 : 1 ∈ levelDivisors s R := by
    simp [levelDivisors, Nat.one_mem_divisors.mpr
      (BoundingSieve.prodPrimes_ne_zero (s := s)), hR]
  simp [candidateLambda, h1, candidatePartial_one, muR,
    (finiteDenominator_pos s R hR).ne']

theorem candidateLambda_abs_le_prime_product (s : BoundingSieve) (R d : ℕ)
    (hR : 1 ≤ R) (hd : d ∈ levelDivisors s R) :
    |candidateLambda s R d| ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
  have hdP := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hsf := BoundingSieve.squarefree_of_dvd_prodPrimes (s := s) hdP
  have hm : |muR d| = 1 := by
    unfold muR
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsf
  have hp : 0 ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
    apply Finset.prod_nonneg
    intro p hpd
    exact (inv_pos.mpr (sub_pos.mpr (s.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hpd) ((Nat.dvd_of_mem_primeFactors hpd).trans hdP)))).le
  have hG := finiteDenominator_pos s R hR
  have hpart := candidatePartial_nonneg s R d
  have hratio : candidatePartial s R d / finiteDenominator s R ≤ 1 := by
    apply (div_le_iff₀ hG).mpr
    simpa using candidatePartial_le s R d
  rw [candidateLambda, ite_eq_left hd, abs_mul, abs_mul, hm, one_mul,
    abs_of_nonneg hp, abs_div, abs_of_nonneg hpart, abs_of_pos hG]
  simpa using mul_le_mul_of_nonneg_left hratio hp

/-- The usual 3-to-the-number-of-prime-factors bound, once the local
two-root factors satisfy the explicit elementary bound by three. -/
theorem candidateLambda_abs_le_three_pow (s : BoundingSieve) (R : ℕ)
    (hR : 1 ≤ R)
    (hlocal : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → (1 - s.nu p)⁻¹ ≤ 3)
    (d : ℕ) :
    |candidateLambda s R d| ≤ (3 : ℝ) ^ d.primeFactors.card := by
  by_cases hd : d ∈ levelDivisors s R
  · have hdP := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    calc
      _ ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ :=
        candidateLambda_abs_le_prime_product s R d hR hd
      _ ≤ ∏ _p ∈ d.primeFactors, (3 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro p hpd
          exact (inv_pos.mpr (sub_pos.mpr (s.nu_lt_one_of_prime p
            (Nat.prime_of_mem_primeFactors hpd) ((Nat.dvd_of_mem_primeFactors hpd).trans hdP)))).le
        · intro p hpd
          exact hlocal p (Nat.prime_of_mem_primeFactors hpd)
            ((Nat.dvd_of_mem_primeFactors hpd).trans hdP)
      _ = _ := by simp
  · simp [candidateLambda, hd]

/-- The two forbidden residues for a primitive pair of affine forms,
over any field (in particular a prime residue field). -/
def affineRootSet {K : Type*} [Field K] [DecidableEq K]
    (A B p u : K) : Finset K := {-A / u, B / p}

theorem affine_product_zero_iff {K : Type*} [Field K]
    (A B p u t : K) (hp : p ≠ 0) (hu : u ≠ 0) :
    (A + u * t) * (B - p * t) = 0 ↔ t = -A / u ∨ t = B / p := by
  rw [_root_.mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      apply (eq_div_iff hu).mpr
      linear_combination h
    · right
      apply (eq_div_iff hp).mpr
      linear_combination -h
  · rintro (h | h)
    · left
      have ht := (eq_div_iff hu).mp h
      linear_combination ht
    · right
      have ht := (eq_div_iff hp).mp h
      linear_combination -ht

theorem affine_roots_coincide_iff {K : Type*} [Field K]
    (A B p u : K) (hp : p ≠ 0) (hu : u ≠ 0) :
    -A / u = B / p ↔ p * A + u * B = 0 := by
  rw [div_eq_div_iff hu hp]
  constructor <;> intro h <;> linear_combination -h

theorem affineRootSet_card {K : Type*} [Field K] [DecidableEq K]
    (A B p u : K) (hp : p ≠ 0) (hu : u ≠ 0) :
    (affineRootSet A B p u).card = if p * A + u * B = 0 then 1 else 2 := by
  by_cases h : p * A + u * B = 0
  · have heq := (affine_roots_coincide_iff A B p u hp hu).mpr h
    simp [affineRootSet, h, heq]
  · have hne : -A / u ≠ B / p := by
      intro heq
      exact h ((affine_roots_coincide_iff A B p u hp hu).mp heq)
    simp [affineRootSet, h, hne]

/-- Actual local one-or-two root count, with no assumed sieve density. -/
theorem affine_product_root_count {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (A B p u : K) (hp : p ≠ 0) (hu : u ≠ 0) :
    ((Finset.univ : Finset K).filter
      (fun t => (A + u * t) * (B - p * t) = 0)).card =
        if p * A + u * B = 0 then 1 else 2 := by
  have hset : ((Finset.univ : Finset K).filter
      (fun t => (A + u * t) * (B - p * t) = 0)) = affineRootSet A B p u := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, affineRootSet,
      Finset.mem_insert, Finset.mem_singleton]
    exact affine_product_zero_iff A B p u t hp hu
  rw [hset]
  exact affineRootSet_card A B p u hp hu

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.selberg_exact_diagonal
#print axioms GoldbachChowla.PublicSupplement.Fractional.finite_selberg_main_lower
#print axioms GoldbachChowla.PublicSupplement.Fractional.finite_lambda_squared_upper
#print axioms GoldbachChowla.PublicSupplement.Fractional.candidateLambda_one
#print axioms GoldbachChowla.PublicSupplement.Fractional.candidateLambda_abs_le_three_pow
#print axioms GoldbachChowla.PublicSupplement.Fractional.affine_product_root_count
