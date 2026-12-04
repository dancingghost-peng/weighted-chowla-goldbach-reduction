import GoldbachChowla.Certificate.EnumerationNull

/-! Almost-everywhere coverage of the actual floor cells by the actual
parent enumerator. The exceptional equality budget is a countable mesh. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GoldbachChowla.Certificate

def meshGrid (n r : ℕ) : Set (Fin r → ℝ) :=
  Set.range (fun a : Fin r → ℕ => fun i => (a i : ℝ) / (n : ℝ))

theorem meshGrid_countable (n r : ℕ) : (meshGrid n r).Countable :=
  Set.countable_range _

theorem meshGrid_volume_zero (n r : ℕ) (hr : 0 < r) :
    volume (meshGrid n r) = 0 := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact (meshGrid_countable n r).measure_zero volume

theorem floorPrefix_strict_budget_ae (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    ∀ᵐ x : Fin r → ℝ, actualDensityDomain r x →
      (floorPrefix n (List.ofFn x)).sum +
        (floorPrefix n (List.ofFn x)).getLastD 0 < n := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  filter_upwards [(meshGrid_countable n r).ae_notMem volume] with x hnot
  intro hx
  have hle := floorPrefix_budget n r x hx
  apply lt_of_le_of_ne hle
  intro heq
  exact hnot (floorPrefix_boundary_grid n r hn x hx heq)

theorem floorPrefix_rough_of_coordinates (n r : ℕ) (x : Fin r → ℝ)
    (hrough : ∀ i, (1 / 8 : ℝ) ≤ x i) :
    ∀ a ∈ floorPrefix n (List.ofFn x), n / 8 ≤ a := by
  intro a ha
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  have hnonneg : 0 ≤ (n : ℝ) * x i :=
    mul_nonneg (Nat.cast_nonneg n) ((by norm_num : (0 : ℝ) ≤ 1 / 8).trans (hrough i))
  apply (Nat.le_floor_iff hnonneg).mpr
  have hdiv : ((n / 8 : ℕ) : ℝ) * 8 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self n 8)
  have h := mul_le_mul_of_nonneg_left (hrough i) (Nat.cast_nonneg n)
  nlinarith

/-- Even the weak coordinate threshold is sufficient; no boundary coverage
or null-set conclusion is assumed as an interface. -/
theorem floorPrefix_enumerated_ae (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    ∀ᵐ x : Fin r → ℝ, actualDensityDomain r x →
      (∀ i, (1 / 8 : ℝ) ≤ x i) →
      floorPrefix n (List.ofFn x) ∈ enumerateParents (r + 1) n := by
  filter_upwards [floorPrefix_strict_budget_ae n r hn hr] with x hbudget
  intro hx hrough
  apply enumerateParents_covers (r + 1) n (floorPrefix n (List.ofFn x))
  · simp
  · exact floorPrefix_ordered_on_domain n r x hx
  · exact floorPrefix_rough_of_coordinates n r x hrough
  · exact hbudget hx

theorem floorPrefix_enumerated_ae_of_projection_rough (n r : ℕ)
    (hn : 0 < n) (hr : 0 < r) :
    ∀ᵐ x : Fin r → ℝ, actualDensityDomain r x →
      (∀ u ∈ projectionVector r x, (1 / 8 : ℝ) < u) →
      floorPrefix n (List.ofFn x) ∈ enumerateParents (r + 1) n := by
  filter_upwards [floorPrefix_enumerated_ae n r hn hr] with x hcover
  intro hx hrough
  apply hcover hx
  intro i
  exact (hrough (x i) (by simp [projectionVector])).le

end GoldbachChowla.Certificate
