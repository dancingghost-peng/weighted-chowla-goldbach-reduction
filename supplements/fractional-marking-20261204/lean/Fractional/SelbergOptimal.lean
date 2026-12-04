import Fractional.SelbergInversion

/-! Actual attainment of the finite Selberg minimum.

The optimizing diagonal vector is explicitly inverted on the divisor
lattice.  Thus the main quadratic value is proved, not included as an
assumption.  Bounds on the coefficients of this inverse must still be
connected to the classical candidate weights in `SelbergFinite` before
using an analytic CRT remainder estimate.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional

open Finset Nat ArithmeticFunction BoundingSieve

def minimizingDiagonal (s : BoundingSieve) (R r : ℕ) : ℝ :=
  if r ∈ levelDivisors s R then
    muR r * s.selbergTerms r / finiteDenominator s R
  else 0

def minimizingWeight (s : BoundingSieve) (R : ℕ) : ℕ → ℝ :=
  inverseSelbergWeight s (minimizingDiagonal s R)

theorem minimizingDiagonal_zero_above (s : BoundingSieve) (R r : ℕ)
    (hr : R < r) : minimizingDiagonal s R r = 0 := by
  simp [minimizingDiagonal, levelDivisors, Nat.not_le.mpr hr]

theorem minimizingWeight_zero_above (s : BoundingSieve) (R d : ℕ)
    (hd : R < d) : minimizingWeight s R d = 0 := by
  exact inverseSelbergWeight_zero_above s (minimizingDiagonal s R) R d
    (fun r hr => minimizingDiagonal_zero_above s R r hr) hd

theorem minimizingDiagonal_normalization (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    (∑ r ∈ levelDivisors s R, muR r * minimizingDiagonal s R r) = 1 := by
  have hG := finiteDenominator_pos s R hR
  calc
    _ = ∑ r ∈ levelDivisors s R, s.selbergTerms r / finiteDenominator s R := by
      apply Finset.sum_congr rfl
      intro r hr
      have hsf := BoundingSieve.squarefree_of_mem_divisors_prodPrimes (s := s)
        (Finset.mem_filter.mp hr).1
      have hmu : muR r ^ 2 = 1 := by
        unfold muR
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      rw [minimizingDiagonal, ite_eq_left hr]
      calc
        _ = muR r ^ 2 * s.selbergTerms r / finiteDenominator s R := by ring
        _ = _ := by rw [hmu, one_mul]
    _ = 1 := by
      rw [← Finset.sum_div]
      change finiteDenominator s R / finiteDenominator s R = 1
      exact div_self hG.ne'

theorem minimizingDiagonal_energy (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    (∑ r ∈ levelDivisors s R,
      minimizingDiagonal s R r ^ 2 / s.selbergTerms r) =
        1 / finiteDenominator s R := by
  have hG := finiteDenominator_pos s R hR
  calc
    _ = ∑ r ∈ levelDivisors s R,
        s.selbergTerms r / finiteDenominator s R ^ 2 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hdP := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
      have hv := BoundingSieve.selbergTerms_pos (s := s) hdP
      have hsf := BoundingSieve.squarefree_of_dvd_prodPrimes (s := s) hdP
      have hmu : muR r ^ 2 = 1 := by
        unfold muR
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      rw [minimizingDiagonal, ite_eq_left hr, div_pow, mul_pow, hmu, one_mul]
      field_simp [hv.ne', hG.ne']
    _ = 1 / finiteDenominator s R := by
      rw [← Finset.sum_div]
      change finiteDenominator s R / finiteDenominator s R ^ 2 =
        1 / finiteDenominator s R
      field_simp [hG.ne']

theorem minimizingWeight_one (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    minimizingWeight s R 1 = 1 := by
  have hfull := selbergTransform_mobius_normalization s (minimizingWeight s R)
  calc
    _ = ∑ r ∈ s.prodPrimes.divisors,
        muR r * selbergTransform s (minimizingWeight s R) r := hfull.symm
    _ = ∑ r ∈ s.prodPrimes.divisors, muR r * minimizingDiagonal s R r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [minimizingWeight, selbergTransform_inverse s (minimizingDiagonal s R) r hr]
    _ = ∑ r ∈ levelDivisors s R, muR r * minimizingDiagonal s R r := by
      unfold levelDivisors
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r hr
      by_cases hle : r ≤ R
      · simp [hle]
      · simp [hle, minimizingDiagonal_zero_above s R r (Nat.lt_of_not_ge hle)]
    _ = 1 := minimizingDiagonal_normalization s R hR

/-- The explicit inverse weights really attain the finite minimum. -/
theorem minimizingWeight_main (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    s.mainSum (BoundingSieve.lambdaSquared (minimizingWeight s R)) =
      1 / finiteDenominator s R := by
  rw [selberg_exact_level_diagonal s (minimizingWeight s R) R
    (fun d hd => minimizingWeight_zero_above s R d hd)]
  calc
    _ = ∑ r ∈ levelDivisors s R,
        minimizingDiagonal s R r ^ 2 / s.selbergTerms r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [minimizingWeight,
        selbergTransform_inverse s (minimizingDiagonal s R) r (Finset.mem_filter.mp hr).1]
    _ = _ := minimizingDiagonal_energy s R hR

/-- A genuine finite Selberg upper inequality with its minimizer.
The error is the literal finite arithmetic remainder defined by Mathlib;
no analytic estimate for it is assumed in this theorem. -/
theorem siftedSum_le_optimized_finite (s : BoundingSieve) (R : ℕ) (hR : 1 ≤ R) :
    s.siftedSum ≤ s.totalMass / finiteDenominator s R +
      s.errSum (BoundingSieve.lambdaSquared (minimizingWeight s R)) := by
  have hu := finite_lambda_squared_upper s (minimizingWeight s R)
    (minimizingWeight_one s R hR)
  rw [minimizingWeight_main s R hR] at hu
  simpa [div_eq_mul_inv] using hu

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.minimizingWeight_main
#print axioms GoldbachChowla.PublicSupplement.Fractional.siftedSum_le_optimized_finite
