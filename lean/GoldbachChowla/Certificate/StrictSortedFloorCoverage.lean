import GoldbachChowla.Certificate.EnumerationNull
import GoldbachChowla.Certificate.FloorCharge

/-! Pointwise parent coverage for strictly sorted projected coordinates.

For a strictly increasing prime-factor vector the last free coordinate is
strictly smaller than the dependent coordinate.  This gives the strict
integer budget at every point, including mesh endpoints.  No exceptional
set or almost-everywhere coverage hypothesis is used.

These are geometric certificate bridges, not an arithmetic source-mass
estimate or a prime-tuple reconstruction theorem.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.Certificate

/-- A genuine gap between the last free coordinate and its dependent
coordinate gives a strict floor budget for every positive mesh. -/
theorem floorPrefix_strict_budget_of_free_gap (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) (x : Fin r → ℝ)
    (hnonneg : ∀ u ∈ List.ofFn x, 0 ≤ u)
    (hgap : (List.ofFn x).sum + (List.ofFn x).getD (r - 1) 0 < 1) :
    (floorPrefix n (List.ofFn x)).sum +
      (floorPrefix n (List.ofFn x)).getLastD 0 < n := by
  let X := List.ofFn x
  let t := floorPrefix n X
  have hlen : t.length = r := by simp [t, X]
  have hcube : ProjectionCube n t X := floorPrefix_cube n X hnonneg
  have hsum := (projectionCube_sum n t X hcube).1
  have hi : t.length - 1 < t.length := by omega
  have hlast := (projectionCube_get n t X hcube (t.length - 1) hi).1
  rw [← getLastD_eq_getD_pred_length t] at hlast
  have hgap' : X.sum + X.getD (t.length - 1) 0 < 1 := by
    simpa only [hlen] using hgap
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hscaled := mul_lt_mul_of_pos_left hgap' hnreal
  have hbudget : (t.sum : ℝ) + (t.getLastD 0 : ℝ) < (n : ℝ) := by
    nlinarith [hsum, hlast, hscaled]
  exact_mod_cast hbudget

/-- Strict sorting supplies the required free/dependent gap.  The actual
density-domain hypothesis supplies coordinate nonnegativity and a nonempty
free vector; it is not replaced by an almost-everywhere statement. -/
theorem floorPrefix_strict_budget_of_strict_projection (n r : ℕ)
    (hn : 0 < n) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hstrict : (projectionVector r x).Pairwise (· < ·)) :
    (floorPrefix n (List.ofFn x)).sum +
      (floorPrefix n (List.ofFn x)).getLastD 0 < n := by
  have hlength : 2 ≤ r + 1 := by
    simpa only [projectionVector_length] using hx.1.2.2
  have hr : 0 < r := by omega
  have hi : r - 1 < (List.ofFn x).length := by
    simp only [List.length_ofFn]
    omega
  have hmem : (List.ofFn x).getD (r - 1) 0 ∈ List.ofFn x := by
    rw [List.getD_eq_getElem (List.ofFn x) 0 hi]
    exact List.getElem_mem hi
  change ((List.ofFn x) ++ [1 - ∑ i, x i]).Pairwise (· < ·) at hstrict
  have hlast : (List.ofFn x).getD (r - 1) 0 < 1 - ∑ i, x i :=
    (List.pairwise_append.mp hstrict).2.2 _ hmem _ (by simp)
  have hgap : (List.ofFn x).sum + (List.ofFn x).getD (r - 1) 0 < 1 := by
    rw [List.sum_ofFn]
    linarith
  exact floorPrefix_strict_budget_of_free_gap n r hn hr x
    (projectionCoordinates_nonneg r x hx) hgap

/-- Every strictly sorted, effective rough point reaches the literal
parent enumerator.  The strict `1/8` threshold matches the already proved
nonzero-source support after small-coordinate cancellation. -/
theorem floorPrefix_enumerated_of_strict_projection (n r : ℕ)
    (hn : 0 < n) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hstrict : (projectionVector r x).Pairwise (· < ·))
    (hrough : ∀ u ∈ projectionVector r x, (1 / 8 : ℝ) < u) :
    floorPrefix n (List.ofFn x) ∈ enumerateParents (r + 1) n := by
  apply enumerateParents_covers (r + 1) n (floorPrefix n (List.ofFn x))
  · simp
  · exact floorPrefix_ordered_on_domain n r x hx
  · apply floorPrefix_large_coordinate_lower n (List.ofFn x)
    intro u hu
    exact hrough u (List.mem_append.mpr (Or.inl hu))
  · exact floorPrefix_strict_budget_of_strict_projection n r hn x hx hstrict

/-- The existing pointwise floor charge applies to every strictly sorted
actual-domain point, including points on a mesh hyperplane. -/
theorem actualLossIntegrand_le_floorCharge_of_strict_projection (n r : ℕ)
    (hn : 8 ≤ n) (x : Fin r → ℝ) (hx : actualDensityDomain r x)
    (hstrict : (projectionVector r x).Pairwise (· < ·)) :
    actualLossIntegrand r x ≤
      (cellCharge n (floorPrefix n (List.ofFn x)) : ℝ) / scale * (n : ℝ)^r := by
  apply actualLossIntegrand_le_floorCharge n hn r x hx
  exact floorPrefix_strict_budget_of_strict_projection n r (by omega) x hx hstrict

end GoldbachChowla.Certificate
