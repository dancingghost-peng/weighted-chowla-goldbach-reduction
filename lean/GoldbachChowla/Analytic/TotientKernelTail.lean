import GoldbachChowla.Analytic.TotientSquareTail
import GoldbachChowla.Analytic.TotientCoefficients

/-! Finite, upper-cutoff-uniform bounds for the actual 1/(n*phi(n))
kernel and the actual Moebius/phi(n^2) coefficient. These are elementary
tools for the coefficient truncation, not a GY asymptotic estimate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

theorem abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  unfold muR
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

theorem reciprocal_totient_kernel_le_square (n : ℕ) (hn : 0 < n) :
    1/((n : ℝ)*n.totient) ≤ 1/(n.totient : ℝ)^2 := by
  have hphi : (0 : ℝ) < n.totient := by exact_mod_cast (Nat.totient_pos.mpr hn)
  have hle : (n.totient : ℝ) ≤ n := by exact_mod_cast (Nat.totient_le n)
  apply one_div_le_one_div_of_le (sq_pos_of_pos hphi)
  nlinarith

theorem reciprocal_totient_kernel_finite_tail {K : ℕ} (hK : 0 < K) (M : ℕ) :
    (∑ n ∈ Finset.Icc (K+1) M, 1/((n : ℝ)*n.totient)) ≤
      2*Real.exp 3/K := by
  apply le_trans _ (paper_reciprocal_totient_square_finite_tail hK M)
  exact Finset.sum_le_sum (fun n hn => reciprocal_totient_kernel_le_square n
    (by have h := (Finset.mem_Icc.mp hn).1; omega))

theorem moebius_totient_square_finite_tail {K : ℕ} (hK : 0 < K) (M : ℕ) :
    (∑ b ∈ Finset.Icc (K+1) M, |muR b|/(Nat.totient (b^2) : ℝ)) ≤
      2*Real.exp 3/K := by
  apply le_trans _ (reciprocal_totient_kernel_finite_tail hK M)
  apply Finset.sum_le_sum
  intro b _
  rw [totient_square, Nat.cast_mul]
  exact div_le_div_of_nonneg_right (abs_muR_le_one b) (by positivity)

end GoldbachChowla
