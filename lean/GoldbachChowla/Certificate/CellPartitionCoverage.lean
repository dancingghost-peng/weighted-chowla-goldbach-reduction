import GoldbachChowla.Certificate.CellPartition
import GoldbachChowla.Certificate.CellGeometryChargeDomain
import GoldbachChowla.Certificate.EnumerationAE

/-! The actual nonzero integrand is covered almost everywhere by the actual
enumerated half-open floor cells. Small-coordinate cancellation, floor
uniqueness and enumeration coverage are all proved ingredients. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace GoldbachChowla.Certificate

theorem actualLossIntegrand_nonzero_domain (r : ℕ) (x : Fin r → ℝ)
    (hx : actualLossIntegrand r x ≠ 0) : actualDensityDomain r x := by
  by_contra hnot
  exact hx (actualLossIntegrand_eq_zero_of_not_domain r x hnot)

theorem actualLossIntegrand_nonzero_large (r : ℕ) (x : Fin r → ℝ)
    (hx : actualLossIntegrand r x ≠ 0) :
    ∀ u ∈ projectionVector r x, (1/8 : ℝ) < u := by
  intro u hu
  by_contra hnot
  exact hx (actualLossIntegrand_eq_zero_of_small_coordinate r x ⟨u, hu, not_lt.mp hnot⟩)

theorem actualLossIntegrand_enumerated_floor_ae (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    ∀ᵐ x : Fin r → ℝ, actualLossIntegrand r x ≠ 0 →
      floorPrefix n (List.ofFn x) ∈ enumerateParents (r+1) n := by
  filter_upwards [floorPrefix_enumerated_ae_of_projection_rough n r hn hr] with x hx
  intro hnonzero
  exact hx (actualLossIntegrand_nonzero_domain r x hnonzero)
    (actualLossIntegrand_nonzero_large r x hnonzero)

theorem actualLossIntegrand_halfOpen_cells_cover_ae (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) :
    ∀ᵐ x : Fin r → ℝ, actualLossIntegrand r x ≠ 0 →
      ∃ t ∈ (enumerateParents (r+1) n).toFinset, x ∈ halfOpenProjectionCell n r t := by
  filter_upwards [actualLossIntegrand_enumerated_floor_ae n r hn hr] with x hx
  intro hnonzero
  have hdomain := actualLossIntegrand_nonzero_domain r x hnonzero
  refine ⟨floorPrefix n (List.ofFn x), List.mem_toFinset.mpr (hx hnonzero), ?_⟩
  apply mem_halfOpenProjectionCell_floorPrefix n hn r x
  intro i
  exact le_of_lt (projectionVector_positive_on_domain r x hdomain (x i)
    (by simp [projectionVector]))

end GoldbachChowla.Certificate
