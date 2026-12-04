import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The one-sided scalar implication. This module proves no analytic estimate.
Its inputs are explicit inequalities to be supplied by the actual-source
assembly. No fixed positive delta and no absolute core bound is required. -/

set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

def certifiedDensity : ℝ := 2925995311963 / 12500000000000

theorem certifiedDensity_margin :
    (1 / 5 : ℝ) < certifiedDensity - (1 / 30) * (1 + 1 / 10000) - 1 / 10000 := by
  norm_num [certifiedDensity]

theorem scalar_one_fifth_one_sided
    (RPP RF P logScale B core density err : ℝ)
    (hL : 0 ≤ logScale) (hP : 0 ≤ P)
    (hledger : RF = density * P - logScale * core + err)
    (hminorant : RF ≤ RPP)
    (hcertificate : certifiedDensity ≤ density)
    (hnormalization : logScale * B ≤ (1 + 1 / 10000) * P)
    (herror : -(1 / 10000) * P ≤ err)
    (hcore : core ≤ (1 / 30) * B) :
    (1 / 5) * P ≤ RPP := by
  have hl := mul_le_mul_of_nonneg_left hcore hL
  have hn := mul_le_mul_of_nonneg_left hnormalization
    (show (0 : ℝ) ≤ 1 / 30 by norm_num)
  have hc := mul_le_mul_of_nonneg_right hcertificate hP
  have heq : logScale * ((1 / 30) * B) = (1 / 30) * (logScale * B) := by ring
  rw [heq] at hl
  have hm := mul_le_mul_of_nonneg_right (le_of_lt certifiedDensity_margin) hP
  nlinarith only [hl, hn, hc, hm, hledger, hminorant, herror]

/-- The absolute budget is only a stronger sufficient corollary. -/
theorem scalar_one_fifth_of_absolute
    (RPP RF P logScale B core density err : ℝ)
    (hL : 0 ≤ logScale) (hP : 0 ≤ P)
    (hledger : RF = density * P - logScale * core + err)
    (hminorant : RF ≤ RPP)
    (hcertificate : certifiedDensity ≤ density)
    (hnormalization : logScale * B ≤ (1 + 1 / 10000) * P)
    (herror : -(1 / 10000) * P ≤ err)
    (hcore : |core| ≤ (1 / 30) * B) :
    (1 / 5) * P ≤ RPP :=
  scalar_one_fifth_one_sided RPP RF P logScale B core density err
    hL hP hledger hminorant hcertificate hnormalization herror
    ((le_abs_self core).trans hcore)

end GoldbachChowla
