import GoldbachChowla.Certificate.CellGeometryProjection
import Mathlib.Algebra.Order.Floor.Ring

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.Certificate

/-- The actual mesh prefix of a real projected point. -/
def floorPrefix (n : ℕ) (X : List ℝ) : List ℕ :=
  X.map (fun x : ℝ => ⌊(n : ℝ)*x⌋₊)

@[simp] theorem floorPrefix_length (n : ℕ) (X : List ℝ) :
    (floorPrefix n X).length = X.length := by simp [floorPrefix]

theorem floorPrefix_cube (n : ℕ) (X : List ℝ) (hX : ∀ x ∈ X, 0 ≤ x) :
    ProjectionCube n (floorPrefix n X) X := by
  unfold ProjectionCube floorPrefix
  revert hX
  induction X with
  | nil => intro _; exact List.Forall₂.nil
  | cons x X ih =>
      intro hX
      apply List.Forall₂.cons
      · exact ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hX x (by simp))),
          (Nat.lt_floor_add_one ((n : ℝ)*x)).le⟩
      · exact ih (fun y hy => hX y (by simp [hy]))

theorem floorPrefix_pairwise (n : ℕ) (X : List ℝ) (hX : X.Pairwise (· ≤ ·)) :
    (floorPrefix n X).Pairwise (· ≤ ·) := by
  unfold floorPrefix
  exact List.Pairwise.map _ (fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))) hX

theorem projectionCoordinates_nonneg (r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) : ∀ u ∈ List.ofFn x, 0 ≤ u := by
  intro u hu
  have hm : u ∈ projectionVector r x := List.mem_append.mpr (Or.inl hu)
  exact le_of_lt (projectionVector_positive_on_domain r x hx u hm)

theorem floorPrefix_ordered_on_domain (n r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) :
    (floorPrefix n (List.ofFn x)).Pairwise (· ≤ ·) := by
  have h : (List.ofFn x).Pairwise (· ≤ ·) := (List.pairwise_append.mp hx.2).1
  exact floorPrefix_pairwise n (List.ofFn x) h

theorem floorPrefix_encloses_actual_projection (n r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) :
    CellEncloses n (cellBounds n (floorPrefix n (List.ofFn x))) (projectionVector r x) := by
  have hlen : 2 ≤ r+1 := by
    simpa only [projectionVector_length] using hx.1.2.2
  have ht : 0 < (floorPrefix n (List.ofFn x)).length := by
    simp only [floorPrefix_length, List.length_ofFn]
    omega
  exact cellBounds_encloses_actual_projection n (floorPrefix n (List.ofFn x)) r x ht
    (floorPrefix_cube n (List.ofFn x) (projectionCoordinates_nonneg r x hx)) hx

/-- In particular the actual checker never rejects the mesh cell belonging
to an actual point of the integration domain. -/
theorem floorPrefix_not_rejected_on_domain (n : ℕ) (hn : 0 < n) (r : ℕ) (x : Fin r → ℝ)
    (hx : actualDensityDomain r x) :
    rejected n (cellBounds n (floorPrefix n (List.ofFn x))) = false := by
  cases h : rejected n (cellBounds n (floorPrefix n (List.ofFn x))) with
  | false => rfl
  | true =>
      exact False.elim (rejected_excludes_actualDensityDomain n hn
        (floorPrefix n (List.ofFn x)) r x (floorPrefix_encloses_actual_projection n r x hx) h hx)

end GoldbachChowla.Certificate
