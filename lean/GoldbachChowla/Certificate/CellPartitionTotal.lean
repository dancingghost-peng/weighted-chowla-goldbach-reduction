import GoldbachChowla.Certificate.CellPartitionCoverage
import GoldbachChowla.Certificate.EnumerationStructure
import GoldbachChowla.Certificate.CellCapsIntegral

/-! The actual base-grid integral enclosure.  All domain coverage,
integrability, charge soundness, and projection-volume facts are proved
ingredients; no pointwise or integral certificate bound is assumed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace GoldbachChowla.Certificate

theorem actualDensityLoss_eq_sum_enumerated_cells (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) :
    actualDensityLoss r = ∑ t ∈ (enumerateParents (r+1) n).toFinset,
      ∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x := by
  apply actualDensityLoss_eq_sum_halfOpenProjectionCells n hn r _
  · intro t ht
    simpa using enumerateParents_length (r+1) n t (List.mem_toFinset.mp ht)
  · exact actualLossIntegrand_halfOpen_cells_cover_ae n r hn hr

/-- Complete soundness of the actual checker's unrefined finite grid.
The right side is the actual finite sum, rather than a recorded row. -/
theorem actualDensityLoss_le_baseGrid (n r : ℕ) (hn : 8 ≤ n) (hr : 0 < r) :
    actualDensityLoss r ≤
      (∑ t ∈ (enumerateParents (r+1) n).toFinset, (cellCharge n t : ℝ))/scale := by
  rw [actualDensityLoss_eq_sum_enumerated_cells n r (by omega) hr, Finset.sum_div]
  apply Finset.sum_le_sum
  intro t ht
  apply integral_actualLoss_cell_le_charge_all n hn r hr t
  simpa using enumerateParents_length (r+1) n t (List.mem_toFinset.mp ht)

end GoldbachChowla.Certificate
