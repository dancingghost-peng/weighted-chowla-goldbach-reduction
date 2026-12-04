import Fractional.SelbergWeightBound

/-! Finite error reorganization for the same attaining Selberg weights. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.PublicSupplement.Fractional
open Finset Nat BoundingSieve

theorem sum_lcm_divisors_extend (F : ℕ → ℕ → ℕ → ℝ) (P : ℕ) :
    (∑ q ∈ P.divisors, ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
      if q = d.lcm e then F d e q else 0) =
    ∑ q ∈ P.divisors, ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
      if q = d.lcm e then F d e q else 0 := by
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.mem_divisors] at hq
  suffices hh : ∀ d e, (d ∣ q ∧ e ∣ q ∧ q = d.lcm e) = (q = d.lcm e) by
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hq.2 hq.1, Finset.sum_filter,
      Finset.ite_sum_zero, ← ite_and, hh]
  simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]

theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0) (w E : ℕ → ℝ) :
    (∑ q ∈ P.divisors, lambdaSquared w q * E q) =
      ∑ d ∈ P.divisors, ∑ e ∈ P.divisors, w d*w e*E (d.lcm e) := by
  calc
    _ = ∑ q ∈ P.divisors, ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
        if q = d.lcm e then w d*w e*E q else 0 := by
      simp [lambdaSquared, Finset.sum_mul]
    _ = ∑ q ∈ P.divisors, ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
        if q = d.lcm e then w d*w e*E q else 0 := sum_lcm_divisors_extend _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      exact Finset.sum_ite_eq_of_mem' _ _ _ (Nat.mem_divisors.mpr
        ⟨Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd, Nat.dvd_of_mem_divisors he⟩, hP⟩)

theorem abs_lambdaSquared_le (w : ℕ → ℝ) (q : ℕ) :
    |lambdaSquared w q| ≤ lambdaSquared (fun d => |w d|) q := by
  unfold lambdaSquared
  calc
    _ ≤ ∑ d ∈ q.divisors, |∑ e ∈ q.divisors,
        if q = d.lcm e then w d*w e else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
        |if q = d.lcm e then w d*w e else 0| := by
      apply Finset.sum_le_sum
      intro d hd
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

theorem errSum_le_double (s : BoundingSieve) (w : ℕ → ℝ) :
    s.errSum (lambdaSquared w) ≤
      ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
        |w d| * |w e| * |s.rem (d.lcm e)| := by
  calc
    _ ≤ ∑ q ∈ s.prodPrimes.divisors,
        lambdaSquared (fun d => |w d|) q * |s.rem q| := by
      unfold BoundingSieve.errSum
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le w q) (abs_nonneg _)
    _ = _ := sum_lambdaSquared_mul _ s.prodPrimes_ne_zero _ _

def cutoffSixPower (R d : ℕ) : ℝ :=
  if d ≤ R then (6 : ℝ)^d.primeFactors.card else 0

theorem selberg_error_le_sixPower (s : BoundingSieve) (w : ℕ → ℝ) (R : ℕ)
    (hsupport : ∀ d, R < d → w d = 0)
    (hcoef : ∀ d, |w d| ≤ (3 : ℝ)^d.primeFactors.card)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, ∀ e ∈ s.prodPrimes.divisors,
      |s.rem (d.lcm e)| ≤ (2 : ℝ)^(d.primeFactors.card+e.primeFactors.card)) :
    s.errSum (lambdaSquared w) ≤
      (∑ d ∈ levelDivisors s R, (6 : ℝ)^d.primeFactors.card)^2 := by
  apply (errSum_le_double s w).trans
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
        cutoffSixPower R d*cutoffSixPower R e := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      by_cases hdR : d ≤ R
      · by_cases heR : e ≤ R
        · simp only [cutoffSixPower, hdR, heR, if_true]
          calc
            _ ≤ ((3 : ℝ)^d.primeFactors.card * (3 : ℝ)^e.primeFactors.card) *
                (2 : ℝ)^(d.primeFactors.card+e.primeFactors.card) :=
              mul_le_mul (mul_le_mul (hcoef d) (hcoef e) (abs_nonneg _) (by positivity))
                (hrem d hd e he) (abs_nonneg _) (by positivity)
            _ = _ := by
              rw [pow_add]
              calc
                _ = ((3 : ℝ)^d.primeFactors.card * (2 : ℝ)^d.primeFactors.card) *
                    ((3 : ℝ)^e.primeFactors.card * (2 : ℝ)^e.primeFactors.card) := by ring
                _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
        · have hw := hsupport e (lt_of_not_ge heR)
          simp [cutoffSixPower, heR, hw]
      · have hw := hsupport d (lt_of_not_ge hdR)
        simp [cutoffSixPower, hdR, hw]
    _ = (∑ d ∈ s.prodPrimes.divisors, cutoffSixPower R d)^2 := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
    _ = _ := by rw [levelDivisors, Finset.sum_filter]; rfl

end GoldbachChowla.PublicSupplement.Fractional

#print axioms GoldbachChowla.PublicSupplement.Fractional.errSum_le_double
#print axioms GoldbachChowla.PublicSupplement.Fractional.selberg_error_le_sixPower
