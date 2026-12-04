import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Continuous three-factor covering, with no arithmetic hypothesis. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla.PublicSupplement.Fractional

def hingeWeight (lam a : ℝ) : ℝ := max 0 (lam - a) / (3 * lam - 1)

theorem hingeWeight_nonneg {lam a : ℝ} (hlam : (1 : ℝ) / 3 < lam) :
    0 ≤ hingeWeight lam a := by
  have hd : 0 < 3 * lam - 1 := by linarith
  exact div_nonneg (le_max_left _ _) hd.le

theorem hingeWeight_three_cover {lam a b c : ℝ}
    (hlam : (1 : ℝ) / 3 < lam) (hsum : a + b + c ≤ 1) :
    1 ≤ hingeWeight lam a + hingeWeight lam b + hingeWeight lam c := by
  have hd : 0 < 3 * lam - 1 := by linarith
  have ha : lam - a ≤ max 0 (lam - a) := le_max_right _ _
  have hb : lam - b ≤ max 0 (lam - b) := le_max_right _ _
  have hc : lam - c ≤ max 0 (lam - c) := le_max_right _ _
  have hs : 3 * lam - 1 ≤
      max 0 (lam - a) + max 0 (lam - b) + max 0 (lam - c) := by
    linarith
  unfold hingeWeight
  rw [← add_div, ← add_div]
  apply (le_div_iff₀ hd).2
  simpa using hs

theorem simple_hinge_three_cover {a b c : ℝ} (hsum : a + b + c ≤ 1) :
    1 ≤ hingeWeight (26 / 75) a + hingeWeight (26 / 75) b +
      hingeWeight (26 / 75) c := by
  exact hingeWeight_three_cover (by norm_num) hsum

theorem tight_hinge_three_cover {a b c : ℝ} (hsum : a + b + c ≤ 1) :
    1 ≤ hingeWeight (1039 / 3000) a + hingeWeight (1039 / 3000) b +
      hingeWeight (1039 / 3000) c := by
  exact hingeWeight_three_cover (by norm_num) hsum

#print axioms hingeWeight_three_cover
#print axioms simple_hinge_three_cover
#print axioms tight_hinge_three_cover

end GoldbachChowla.PublicSupplement.Fractional
