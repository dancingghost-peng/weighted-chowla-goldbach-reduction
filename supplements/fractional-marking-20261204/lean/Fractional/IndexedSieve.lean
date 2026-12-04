import Fractional.SelbergOptimal

/-! Pull a finite sieve back along an arbitrary value map, retaining
all multiplicities. In particular a quadratic affine product need not
be injective on the parameter interval. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

open Finset Nat ArithmeticFunction BoundingSieve

def indexedSieve {ι : Type*} [DecidableEq ι]
    (s : BoundingSieve) (I : Finset ι) (f : ι → ℕ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ℝ) : BoundingSieve where
  support := I.image f
  prodPrimes := s.prodPrimes
  prodPrimes_squarefree := s.prodPrimes_squarefree
  weights := fun k => ∑ i ∈ I.filter (fun i => f i = k), a i
  weights_nonneg := by
    intro k
    exact Finset.sum_nonneg (fun i hi => ha i)
  totalMass := T
  nu := s.nu
  nu_mult := s.nu_mult
  nu_pos_of_prime := s.nu_pos_of_prime
  nu_lt_one_of_prime := s.nu_lt_one_of_prime

theorem indexed_observable {ι : Type*} [DecidableEq ι]
    (s : BoundingSieve) (I : Finset ι) (f : ι → ℕ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ℝ) (b : ℕ → ℝ) :
    (∑ k ∈ I.image f, (indexedSieve s I f a ha T).weights k * b k) =
      ∑ i ∈ I, a i * b (f i) := by
  calc
    _ = ∑ k ∈ I.image f, ∑ i ∈ I.filter (fun i => f i = k), a i * b (f i) := by
      apply Finset.sum_congr rfl
      intro k hk
      change (∑ i ∈ I.filter (fun i => f i = k), a i) * b k = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem f hi) (fun i => a i * b (f i))

theorem indexed_siftedSum {ι : Type*} [DecidableEq ι]
    (s : BoundingSieve) (I : Finset ι) (f : ι → ℕ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ℝ) :
    (indexedSieve s I f a ha T).siftedSum =
      ∑ i ∈ I, if s.prodPrimes.Coprime (f i) then a i else 0 := by
  have h := indexed_observable s I f a ha T
    (fun k => if s.prodPrimes.Coprime k then 1 else 0)
  unfold BoundingSieve.siftedSum
  change (∑ k ∈ I.image f, if s.prodPrimes.Coprime k then
    (indexedSieve s I f a ha T).weights k else 0) = _
  calc
    _ = ∑ k ∈ I.image f, (indexedSieve s I f a ha T).weights k *
        (if s.prodPrimes.Coprime k then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs <;> simp
    _ = _ := by simpa only [mul_ite, mul_one, mul_zero] using h

theorem indexed_multSum {ι : Type*} [DecidableEq ι]
    (s : BoundingSieve) (I : Finset ι) (f : ι → ℕ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ℝ) (d : ℕ) :
    (indexedSieve s I f a ha T).multSum d =
      ∑ i ∈ I, if d ∣ f i then a i else 0 := by
  have h := indexed_observable s I f a ha T (fun k => if d ∣ k then 1 else 0)
  simpa only [BoundingSieve.multSum, indexedSieve, mul_ite, mul_one, mul_zero] using h

theorem indexed_mainSum {ι : Type*} [DecidableEq ι]
    (s : BoundingSieve) (I : Finset ι) (f : ι → ℕ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ℝ) (w : ℕ → ℝ) :
    (indexedSieve s I f a ha T).mainSum w = s.mainSum w := rfl

theorem indexed_errSum {ι : Type*} [DecidableEq ι]
    (s : BoundingSieve) (I : Finset ι) (f : ι → ℕ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ℝ) (w : ℕ → ℝ) :
    (indexedSieve s I f a ha T).errSum w =
      ∑ d ∈ s.prodPrimes.divisors, |w d| *
        |(∑ i ∈ I, if d ∣ f i then a i else 0) - s.nu d * T| := by
  unfold BoundingSieve.errSum
  apply Finset.sum_congr rfl
  intro d hd
  rw [BoundingSieve.rem, indexed_multSum]
  rfl

/-- Actual finite indexed upper sieve. The remainder contains the
literal divisibility counts, including repeated values of `f`. -/
theorem optimized_indexed_upper {ι : Type*} [DecidableEq ι]
    (s : BoundingSieve) (I : Finset ι) (f : ι → ℕ)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (T : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    (∑ i ∈ I, if s.prodPrimes.Coprime (f i) then a i else 0) ≤
      T / finiteDenominator s R +
        ∑ d ∈ s.prodPrimes.divisors,
          |BoundingSieve.lambdaSquared (minimizingWeight s R) d| *
            |(∑ i ∈ I, if d ∣ f i then a i else 0) - s.nu d * T| := by
  have h := finite_lambda_squared_upper (indexedSieve s I f a ha T)
    (minimizingWeight s R) (minimizingWeight_one s R hR)
  rw [indexed_siftedSum, indexed_mainSum, indexed_errSum,
    minimizingWeight_main s R hR] at h
  simpa only [indexedSieve, one_div, div_eq_mul_inv, one_mul] using h

/-- A concrete quadratic-affine parameter map. Natural absolute value
avoids assuming sign information in the generic finite sieve theorem. -/
def affineProductValue (A B p u t : ℤ) : ℕ :=
  Int.natAbs ((A + u * t) * (B - p * t))

theorem affine_parameter_sieve_upper (s : BoundingSieve)
    (I : Finset ℤ) (A B p u : ℤ) (T : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    (∑ t ∈ I, if s.prodPrimes.Coprime (affineProductValue A B p u t)
      then (1 : ℝ) else 0) ≤
      T / finiteDenominator s R +
        ∑ d ∈ s.prodPrimes.divisors,
          |BoundingSieve.lambdaSquared (minimizingWeight s R) d| *
            |(∑ t ∈ I, if d ∣ affineProductValue A B p u t then (1 : ℝ) else 0) -
              s.nu d * T| := by
  exact optimized_indexed_upper s I (affineProductValue A B p u)
    (fun _ => (1 : ℝ)) (by intro t; norm_num) T R hR

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.indexed_observable
#print axioms GoldbachChowla.PublicSupplement.Fractional.optimized_indexed_upper
#print axioms GoldbachChowla.PublicSupplement.Fractional.affine_parameter_sieve_upper
