import GoldbachChowla.Certificate.CellGeometryFloor
import GoldbachChowla.Certificate.EnumerationCoverage

/-! The only obstruction to a strict parent-enumeration budget is a point
whose free coordinates all belong to the actual mesh. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.Certificate

theorem floorPrefix_last_le_dependent (n r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) :
    ((floorPrefix n (List.ofFn x)).getLastD 0 : ℝ) ≤
      (n : ℝ) * (1 - ∑ i, x i) := by
  let t := floorPrefix n (List.ofFn x)
  have hlen : t.length = r := by simp [t]
  have hc := floorPrefix_encloses_actual_projection n r x hx
  have hlast := hc.lower t.length (by simp [hlen, projectionVector_length])
  rw [cellBounds_lows_getD_last] at hlast
  have hcoord : (projectionVector r x).getD t.length 0 = 1 - ∑ i, x i := by
    rw [hlen]
    simp only [projectionVector]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  rw [hcoord] at hlast
  have hmax : (t.getLastD 0 : ℝ) ≤ ((cellBounds n t).lastLow : ℝ) := by
    change (t.getLastD 0 : ℝ) ≤ ((max (t.getLastD 0) (n - t.sum - t.length) : ℕ) : ℝ)
    exact_mod_cast (Nat.le_max_left (t.getLastD 0) (n - t.sum - t.length))
  exact hmax.trans hlast

theorem floorPrefix_budget (n r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) :
    (floorPrefix n (List.ofFn x)).sum +
      (floorPrefix n (List.ofFn x)).getLastD 0 ≤ n := by
  have hs := (projectionCube_sum n _ _
    (floorPrefix_cube n (List.ofFn x) (projectionCoordinates_nonneg r x hx))).1
  have hl := floorPrefix_last_le_dependent n r x hx
  simp only [List.sum_ofFn] at hs
  exact_mod_cast (show ((floorPrefix n (List.ofFn x)).sum : ℝ) +
    ((floorPrefix n (List.ofFn x)).getLastD 0 : ℝ) ≤ (n : ℝ) by nlinarith)

/-- Equality in the final mesh budget forces equality in every floor bound. -/
theorem floorPrefix_boundary_scaled (n r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x)
    (hboundary : (floorPrefix n (List.ofFn x)).sum +
      (floorPrefix n (List.ofFn x)).getLastD 0 = n) :
    ∀ i, (n : ℝ) * x i = (⌊(n : ℝ) * x i⌋₊ : ℝ) := by
  classical
  have hs := (projectionCube_sum n _ _
    (floorPrefix_cube n (List.ofFn x) (projectionCoordinates_nonneg r x hx))).1
  have hl := floorPrefix_last_le_dependent n r x hx
  have heq : ((floorPrefix n (List.ofFn x)).sum : ℝ) +
      ((floorPrefix n (List.ofFn x)).getLastD 0 : ℝ) = (n : ℝ) := by
    exact_mod_cast hboundary
  have hsum : ((floorPrefix n (List.ofFn x)).sum : ℝ) =
      (n : ℝ) * (List.ofFn x).sum := by
    rw [List.sum_ofFn] at hs ⊢
    nlinarith
  have hfloor : ∀ i, (⌊(n : ℝ) * x i⌋₊ : ℝ) ≤ (n : ℝ) * x i := by
    intro i
    apply Nat.floor_le
    exact mul_nonneg (Nat.cast_nonneg n)
      (projectionCoordinates_nonneg r x hx (x i) (by simp))
  have hsum' : (∑ i, (⌊(n : ℝ) * x i⌋₊ : ℝ)) =
      ∑ i, (n : ℝ) * x i := by
    simpa only [floorPrefix, List.map_ofFn, List.sum_ofFn, Nat.cast_sum,
      Finset.mul_sum, Function.comp_def] using hsum
  intro i
  exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => hfloor j)).mp hsum' i
    (Finset.mem_univ i)).symm

/-- Boundary points belong to the countable grid indexed by natural tuples. -/
theorem floorPrefix_boundary_grid (n r : ℕ) (hn : 0 < n) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x)
    (hboundary : (floorPrefix n (List.ofFn x)).sum +
      (floorPrefix n (List.ofFn x)).getLastD 0 = n) :
    x ∈ Set.range (fun a : Fin r → ℕ => fun i => (a i : ℝ) / (n : ℝ)) := by
  refine ⟨fun i => ⌊(n : ℝ) * x i⌋₊, ?_⟩
  funext i
  apply (div_eq_iff (by exact_mod_cast (Nat.ne_of_gt hn) : (n : ℝ) ≠ 0)).mpr
  simpa only [mul_comm] using (floorPrefix_boundary_scaled n r x hx hboundary i).symm

end GoldbachChowla.Certificate
