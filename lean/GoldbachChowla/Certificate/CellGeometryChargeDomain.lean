import GoldbachChowla.Certificate.CellGeometryChargeTotal
import GoldbachChowla.Certificate.CellCaps

/-! The genuine small-coordinate cancellation removes the all-large
premise from the complete raw/capped charge bounds on the actual domain. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.Certificate

theorem actualLossIntegrand_eq_zero_of_small_coordinate (r : ℕ) (x : Fin r → ℝ)
    (hsmall : ∃ z ∈ projectionVector r x, z ≤ (1/8 : ℝ)) :
    actualLossIntegrand r x = 0 := by
  by_cases hx : actualDensityDomain r x
  · have hz := indexSubsetSum_eq_zero_of_small_coordinate hx.1 hsmall
    simp [actualLossIntegrand, hx, hz]
  · exact actualLossIntegrand_eq_zero_of_not_domain r x hx

/-- Every actual enclosed rough coagulation point is bounded by the real
cast of the actual nonnegative raw charge; small coordinates cancel exactly. -/
theorem actual_weight_le_rawCharge_toNat_unconditional (n : ℕ) (hn : 0 < n)
    (b : CellBounds) (U : List ℝ) (hU : WeightH U) (hcell : CellEncloses n b U) :
    -5*indexSubsetSum U ≤ ((rawCharge n b).toNat : ℝ) := by
  by_cases hsmall : ∃ z ∈ U, z ≤ (1/8 : ℝ)
  · rw [indexSubsetSum_eq_zero_of_small_coordinate hU hsmall]
    simp only [mul_zero]
    exact Nat.cast_nonneg _
  · push_neg at hsmall
    exact actual_weight_le_rawCharge_toNat n hn b U hU hsmall hcell

/-- Both the raw charge and the dimension-dependent caps are proved from
the actual weight and actual checker; no charging bound remains an input. -/
theorem actual_weight_le_cappedCharge_unconditional (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (U : List ℝ) (hcell : CellEncloses n (cellBounds n t) U)
    (hU : WeightH U) (horder : U.Pairwise (· ≤ ·)) :
    -5*indexSubsetSum U ≤ (cappedCharge n (cellBounds n t) : ℝ) :=
  cappedCharge_bound_of_raw n hn t U hcell hU horder
    (actual_weight_le_rawCharge_toNat_unconditional n hn (cellBounds n t) U hU hcell)

theorem actual_projection_cappedCharge_bound (n : ℕ) (hn : 0 < n)
    (t : List ℕ) (r : ℕ) (x : Fin r → ℝ)
    (hcell : CellEncloses n (cellBounds n t) (projectionVector r x))
    (hx : actualDensityDomain r x) :
    -5*indexSubsetSum (projectionVector r x) ≤ (cappedCharge n (cellBounds n t) : ℝ) :=
  actual_weight_le_cappedCharge_unconditional n hn t _ hcell hx.1 hx.2

/-- A genuine domain point receives the proved capped charge in its actual
floor cell; even the cell enclosure is constructed, rather than assumed. -/
theorem actual_floor_cappedCharge_bound (n : ℕ) (hn : 0 < n)
    (r : ℕ) (x : Fin r → ℝ) (hx : actualDensityDomain r x) :
    -5*indexSubsetSum (projectionVector r x) ≤
      (cappedCharge n (cellBounds n (floorPrefix n (List.ofFn x))) : ℝ) :=
  actual_projection_cappedCharge_bound n hn _ r x
    (floorPrefix_encloses_actual_projection n r x hx) hx

end GoldbachChowla.Certificate
