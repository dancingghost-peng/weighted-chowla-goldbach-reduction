import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Arithmetic of the recorded Appendix A rows, not verification that the
grid checker computes those rows or that they bound the actual integrals. -/
set_option autoImplicit false

namespace GoldbachChowla.Certificate

def recordedRefinedRows : List ℕ :=
  [69172732674553, 7158299051598, 245755179053, 13763939729, 1486659363]

theorem recordedRows_sum : recordedRefinedRows.sum = 76592037504296 := by
  norm_num [recordedRefinedRows]

theorem recorded_density :
    (1 : ℚ) - 76592037504296/10^14 = 2925995311963/12500000000000 := by
  norm_num

theorem recorded_strict_margin :
    (2925995311963/12500000000000 : ℚ) - 1/30 - 1/5 =
      27985935889/37500000000000 := by norm_num

theorem recorded_budget_margin :
    (2925995311963/12500000000000 : ℝ) - (1+1/10000)/30 - 1/10000 > 1/5 := by
  norm_num

/-- Only the final arithmetic step; the five genuine integral estimates
are explicit hypotheses, not proved by this lemma. -/
theorem density_of_five_integral_bounds (a b c d e : ℝ)
    (ha : a ≤ 69172732674553/10^14) (hb : b ≤ 7158299051598/10^14)
    (hc : c ≤ 245755179053/10^14) (hd : d ≤ 13763939729/10^14)
    (he : e ≤ 1486659363/10^14) :
    2925995311963/12500000000000 ≤ 1-(a+b+c+d+e) := by
  linarith

end GoldbachChowla.Certificate
