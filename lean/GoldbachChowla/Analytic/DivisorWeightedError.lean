import GoldbachChowla.Analytic.ActualPrefixEnvelope
import Mathlib.Analysis.MeanInequalities

/-! Divisor-weighted Cauchy for actual nonnegative prefix errors. This is
the elementary transfer from an unweighted BV sum to the weighted tail sum;
the unweighted distribution theorem remains a separate obligation. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem divisorWeightedError_square_le (N : ℕ) (S : Finset ℕ) (E : ℕ → ℝ) (M : ℝ)
    (hS : S ⊆ Finset.Icc 1 N) (hM : 0 ≤ M)
    (hE : ∀ q ∈ S, 0 ≤ E q)
    (hrow : ∀ q ∈ S, E q ≤ M*(q.divisors.card : ℝ)/(q : ℝ)) :
    (∑ q ∈ S, (q.divisors.card : ℝ)*E q)^2 ≤
      (∑ q ∈ S, E q)*M*(1+Real.log N)^8 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun q => Real.sqrt (E q))
    (fun q => (q.divisors.card : ℝ)*Real.sqrt (E q))
  have hsqrt : (∑ q ∈ S, (Real.sqrt (E q))^2) = ∑ q ∈ S, E q := by
    apply Finset.sum_congr rfl
    intro q hq
    exact Real.sq_sqrt (hE q hq)
  have hprod : (∑ q ∈ S, Real.sqrt (E q)*((q.divisors.card : ℝ)*Real.sqrt (E q))) =
      ∑ q ∈ S, (q.divisors.card : ℝ)*E q := by
    apply Finset.sum_congr rfl
    intro q hq
    calc
      _ = (q.divisors.card : ℝ)*(Real.sqrt (E q))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hE q hq)]
  have hsquare : (∑ q ∈ S, ((q.divisors.card : ℝ)*Real.sqrt (E q))^2) =
      ∑ q ∈ S, (q.divisors.card : ℝ)^2*E q := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [mul_pow,Real.sq_sqrt (hE q hq)]
  rw [hsqrt,hprod,hsquare] at hc
  have hm : (∑ q ∈ S, (q.divisors.card : ℝ)^2*E q) ≤ M*(1+Real.log N)^8 := by
    calc
      _ ≤ ∑ q ∈ S, M*((q.divisors.card : ℝ)^3/(q : ℝ)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hh := mul_le_mul_of_nonneg_left (hrow q hq)
          (sq_nonneg (q.divisors.card : ℝ))
        calc
          _ ≤ (q.divisors.card : ℝ)^2*(M*(q.divisors.card : ℝ)/(q : ℝ)) := hh
          _ = _ := by ring
      _ = M*∑ q ∈ S, (q.divisors.card : ℝ)^3/(q : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M*(1+Real.log N)^8 := by
        apply mul_le_mul_of_nonneg_left _ hM
        apply le_trans _ (divisorCount_cube_reciprocal_sum N)
        apply Finset.sum_le_sum_of_subset_of_nonneg hS
        intro q _ _
        positivity
  have hsum : 0 ≤ ∑ q ∈ S, E q := Finset.sum_nonneg hE
  have hh := hc.trans (mul_le_mul_of_nonneg_left hm hsum)
  simpa only [mul_assoc] using hh

theorem actualSource_divisorWeightedError_le (s : Shell) (N : ℕ) (S : Finset ℕ)
    (y : ℕ → ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hy : ∀ q ∈ S, y q ≤ N) (hL : 1 ≤ Real.log N) :
    (∑ q ∈ S, (q.divisors.card : ℝ)*actualSourcePrefixError s N q (y q)) ≤
      Real.sqrt ((∑ q ∈ S, actualSourcePrefixError s N q (y q))*
        (actualSourceEnvelopeConstant*(N : ℝ)*Real.log N)*(1+Real.log N)^8) := by
  apply Real.le_sqrt_of_sq_le
  apply divisorWeightedError_square_le N S (fun q => actualSourcePrefixError s N q (y q))
    (actualSourceEnvelopeConstant*(N : ℝ)*Real.log N) hS
    (mul_nonneg (mul_nonneg actualSourceEnvelopeConstant_pos.le (Nat.cast_nonneg N))
      (Real.log_natCast_nonneg N))
    (fun _ _ => abs_nonneg _)
  intro q hq
  have hqN := Finset.mem_Icc.mp (hS hq)
  exact actualSourcePrefixError_le_divisor_envelope s N q (y q) (by omega)
    hqN.2 (hy q hq) hL

end GoldbachChowla
