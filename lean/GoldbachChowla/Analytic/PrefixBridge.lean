import GoldbachChowla.Basic.Shell
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Ring

/-! A real-prefix bridge needed before replacing the manuscript's supremum
by a finite integer maximum. No BV estimate is assumed or proved here. -/
set_option autoImplicit false
noncomputable section

namespace GoldbachChowla

def intervalPrefixLength (a b y : ℝ) : ℝ := max 0 (min y b - a)

theorem intervalPrefixLength_nonneg (a b y : ℝ) : 0 ≤ intervalPrefixLength a b y :=
  le_max_left _ _

theorem intervalPrefixLength_lipschitz (a b y z : ℝ) :
    |intervalPrefixLength a b y - intervalPrefixLength a b z| ≤ |y-z| := by
  unfold intervalPrefixLength
  rw [max_comm 0 (min y b-a), max_comm 0 (min z b-a)]
  calc
    _ ≤ |(min y b-a)-(min z b-a)| := abs_max_sub_max_le_abs _ _ _
    _ = |min y b-min z b| := congrArg abs (by ring)
    _ ≤ max |y-z| |b-b| := abs_min_sub_min_le_max _ _ _ _
    _ = |y-z| := by simp [abs_nonneg]

def shellPrefixLength (s : Shell) (N : ℕ) (y : ℝ) : ℝ :=
  intervalPrefixLength (s.left*N) (s.right*N) y

theorem shellPrefixLength_lipschitz (s : Shell) (N : ℕ) (y z : ℝ) :
    |shellPrefixLength s N y - shellPrefixLength s N z| ≤ |y-z| :=
  intervalPrefixLength_lipschitz _ _ _ _

/-- At equal discrete prefix sums, moving the profile endpoint by at most
one unit costs at most |density|/phi, rather than zero. -/
theorem prefix_error_transfer (a b y m S density phi E : ℝ)
    (hphi : 0 < phi) (hy : |y-m| ≤ 1)
    (hm : |S-density*intervalPrefixLength a b m/phi| ≤ E) :
    |S-density*intervalPrefixLength a b y/phi| ≤ E+|density|/phi := by
  have hd : |intervalPrefixLength a b m-intervalPrefixLength a b y| ≤ 1 :=
    (intervalPrefixLength_lipschitz a b m y).trans (by simpa [abs_sub_comm] using hy)
  have hcost : |density*(intervalPrefixLength a b m-intervalPrefixLength a b y)/phi|
      ≤ |density|/phi := by
    rw [abs_div, abs_mul, abs_of_pos hphi]
    apply div_le_div_of_nonneg_right _ hphi.le
    nlinarith [abs_nonneg density]
  calc
    _ = |(S-density*intervalPrefixLength a b m/phi) +
        density*(intervalPrefixLength a b m-intervalPrefixLength a b y)/phi| := by
      congr 1
      ring
    _ ≤ |S-density*intervalPrefixLength a b m/phi| +
        |density*(intervalPrefixLength a b m-intervalPrefixLength a b y)/phi| := abs_add_le _ _
    _ ≤ E+|density|/phi := add_le_add hm hcost

end GoldbachChowla
