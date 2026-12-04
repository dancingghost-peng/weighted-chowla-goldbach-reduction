import GoldbachChowla.Analytic.TotientCoefficients
import Mathlib.Tactic

/-! The finite divisor cancellation of the common coefficient main term.
No infinite Euler product or second convolution is needed for this step. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla

theorem commonCoefficient_gcd_main_term (N B : ℕ) (hB : 1 ≤ B) (S : ℕ → ℝ) :
    (∑ b ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N),
      (muR b / ((b : ℝ) * Nat.totient b)) *
        ∑ r ∈ b.divisors, muR r * S (b * N)) = S N := by
  have hdivsum (b : ℕ) : (∑ r ∈ b.divisors, muR r) = if b = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f b)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    unfold muR
    exact_mod_cast h
  have hone : 1 ∈ (Finset.Icc 1 B).filter (fun b => b.Coprime N) := by
    simp [hB]
  calc
    _ = (muR 1 / ((1 : ℝ) * Nat.totient 1)) *
        ∑ r ∈ (1 : ℕ).divisors, muR r * S (1 * N) := by
      have hh := Finset.sum_eq_single_of_mem
        (f := fun b : ℕ => (muR b / ((b : ℝ) * Nat.totient b)) *
          ∑ r ∈ b.divisors, muR r * S (b * N)) 1 hone (by
          intro b hb hbone
          rw [← Finset.sum_mul, hdivsum b, if_neg hbone, zero_mul, mul_zero])
      simpa only [Nat.cast_one] using hh
    _ = S N := by simp [muR]

end GoldbachChowla
