import Fractional.Constants
import Mathlib.Tactic

/-! The computed ceilings really majorize the exact rational cell expressions. -/
set_option autoImplicit false
set_option maxHeartbeats 0

namespace GoldbachChowla.PublicSupplement.Fractional

theorem nodeNumerator_pos (i : ℕ) : 0 < nodeNumerator i := by
  unfold nodeNumerator
  omega

theorem complementNumerator_pos {i j : ℕ} (hi : i ≤ 64) (hj : j ≤ 64) :
    0 < complementNumerator i j := by
  unfold complementNumerator
  omega

theorem cornerDenominator_pos {i j : ℕ} (hi : i ≤ 64) (hj : j ≤ 64) :
    0 < cornerDenominator i j := by
  unfold cornerDenominator
  exact Nat.mul_pos (Nat.mul_pos (nodeNumerator_pos i) (nodeNumerator_pos j))
    (pow_pos (complementNumerator_pos hi hj) 2)

theorem cellDenominator_pos {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    0 < cellDenominator i j := by
  have hi0 : i ≤ 64 := by omega
  have hj0 : j ≤ 64 := by omega
  have hi1 : i + 1 ≤ 64 := by omega
  have hj1 : j + 1 ≤ 64 := by omega
  have h00 := cornerDenominator_pos hi0 hj0
  have h01 := cornerDenominator_pos hi0 hj1
  have h10 := cornerDenominator_pos hi1 hj0
  have h11 := cornerDenominator_pos hi1 hj1
  unfold cellDenominator commonDenominator
  positivity

theorem nat_le_mul_ceilDiv (n q : ℕ) (hq : 0 < q) :
    n ≤ q * ((n + q - 1) / q) := by
  have hm := Nat.mod_lt (n + q - 1) hq
  have he := Nat.mod_add_div (n + q - 1) q
  omega

theorem cellRational_le_charge {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    cellRational i j ≤ (cellCharge i j : ℚ) / roundingScale := by
  have hd : 0 < cellDenominator i j := cellDenominator_pos hi hj
  have hdq : (0 : ℚ) < cellDenominator i j := by exact_mod_cast hd
  have hs : (0 : ℚ) < roundingScale := by norm_num [roundingScale]
  have hc := nat_le_mul_ceilDiv (roundingScale * cellNumerator i j) (cellDenominator i j) hd
  have hc' : cellNumerator i j * roundingScale ≤ cellCharge i j * cellDenominator i j := by
    simpa only [cellCharge, Nat.mul_comm] using hc
  unfold cellRational
  apply (div_le_div_iff₀ hdq hs).2
  exact_mod_cast hc'

def fourCornerRational (i j : ℕ) : ℚ :=
  (155800324000000 : ℚ) / 13689 *
   ((leftNumerator i : ℚ) * leftNumerator j / cornerDenominator i j +
    (leftNumerator i : ℚ) * rightNumerator j / cornerDenominator i (j + 1) +
    (rightNumerator i : ℚ) * leftNumerator j / cornerDenominator (i + 1) j +
    (rightNumerator i : ℚ) * rightNumerator j / cornerDenominator (i + 1) (j + 1))

theorem cellRational_eq_fourCorner {i j : ℕ} (hi : i < 64) (hj : j < 64) :
    cellRational i j = fourCornerRational i j := by
  have hi0 : i ≤ 64 := by omega
  have hj0 : j ≤ 64 := by omega
  have hi1 : i + 1 ≤ 64 := by omega
  have hj1 : j + 1 ≤ 64 := by omega
  have h00 : (cornerDenominator i j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cornerDenominator_pos hi0 hj0))
  have h01 : (cornerDenominator i (j + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cornerDenominator_pos hi0 hj1))
  have h10 : (cornerDenominator (i + 1) j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cornerDenominator_pos hi1 hj0))
  have h11 : (cornerDenominator (i + 1) (j + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cornerDenominator_pos hi1 hj1))
  unfold cellRational cellNumerator cellDenominator fourCornerNumerator commonDenominator fourCornerRational
  push_cast
  field_simp [h00, h01, h10, h11]

#print axioms cellRational_le_charge
#print axioms cellRational_eq_fourCorner

end GoldbachChowla.PublicSupplement.Fractional
