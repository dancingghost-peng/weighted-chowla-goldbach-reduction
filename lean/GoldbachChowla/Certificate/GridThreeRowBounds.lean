import GoldbachChowla.Certificate.GridThreeBase

set_option autoImplicit false

namespace GoldbachChowla.Certificate

/-- Combine slice upper bounds before instantiating the closed numerical row. -/
theorem gridThreePadded_le_step (a start q x y : ℕ)
    (hhead : gridThreeSlice a start 256 ≤ x)
    (htail : gridThreePadded a (start + 256) q ≤ y) :
    gridThreePadded a start (q + 1) ≤ x + y := by
  exact Nat.add_le_add hhead htail

theorem gridThreePadded_le_zero (a start : ℕ) :
    gridThreePadded a start 0 ≤ 0 := by
  exact Nat.le_refl 0

end GoldbachChowla.Certificate
