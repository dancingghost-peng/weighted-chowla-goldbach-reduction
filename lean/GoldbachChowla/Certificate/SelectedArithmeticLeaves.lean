import GoldbachChowla.Certificate.ChildPartition

/-! A literal finite leaf cover for the checker's selected refinement.
The choice is fixed from integer charges before the arithmetic target is
introduced. A minimum of total charges is never used as a pointwise cell
height. Duplicate leaves are harmless for nonnegative upper bounds. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace GoldbachChowla.Certificate

structure ArithmeticLeaf where
  mesh : ℕ
  index : List ℕ
  deriving DecidableEq

def ArithmeticLeaf.charge (a : ArithmeticLeaf) : ℕ := cellCharge a.mesh a.index

def selectedArithmeticLeaves (m : ℕ) (selected : Finset (List ℕ))
    (t : List ℕ) : List ArithmeticLeaf :=
  if t ∈ selected ∧ ((children t).map (cellCharge (2 * m))).sum < cellCharge m t
  then (children t).map (fun u => ⟨2 * m, u⟩)
  else [⟨m, t⟩]

theorem selectedArithmeticLeaves_total (m : ℕ) (selected : Finset (List ℕ))
    (t : List ℕ) :
    ((selectedArithmeticLeaves m selected t).map ArithmeticLeaf.charge).sum =
      selectedCharge m selected t := by
  by_cases hs : t ∈ selected
  · by_cases hc : ((children t).map (cellCharge (2 * m))).sum < cellCharge m t
    · simp [selectedArithmeticLeaves, hs, hc, List.map_map, Function.comp_def,
        ArithmeticLeaf.charge, selectedCharge, refinedCharge, min_eq_right (Nat.le_of_lt hc)]
    · simp [selectedArithmeticLeaves, hs, hc, ArithmeticLeaf.charge, selectedCharge,
        refinedCharge, min_eq_left (Nat.le_of_not_gt hc)]
  · simp [selectedArithmeticLeaves, hs, ArithmeticLeaf.charge, selectedCharge]

theorem selectedArithmeticLeaves_cover (m r : ℕ) (hm : 0 < m)
    (selected : Finset (List ℕ)) (t : List ℕ) (ht : t.length = r)
    (x : Fin r → ℝ) (hx : x ∈ halfOpenProjectionCell m r t) :
    ∃ a ∈ selectedArithmeticLeaves m selected t,
      x ∈ halfOpenProjectionCell a.mesh r a.index := by
  unfold selectedArithmeticLeaves
  split_ifs
  · obtain ⟨u, hu, hxu⟩ := halfOpenProjectionCell_children_cover m hm r t ht x hx
    exact ⟨⟨2 * m, u⟩, List.mem_map.mpr ⟨u, hu, rfl⟩, hxu⟩
  · exact ⟨⟨m, t⟩, by simp, hx⟩

theorem selectedArithmeticLeaves_length (m r : ℕ)
    (selected : Finset (List ℕ)) (t : List ℕ) (ht : t.length = r)
    (a : ArithmeticLeaf) (ha : a ∈ selectedArithmeticLeaves m selected t) :
    a.index.length = r := by
  unfold selectedArithmeticLeaves at ha
  split_ifs at ha
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    exact (children_length t u hu).trans ht
  · have heq : a = ⟨m, t⟩ := by simpa only [List.mem_singleton] using ha
    subst a
    exact ht

def selectedArithmeticCover (m : ℕ) (selected : Finset (List ℕ))
    (parents : List (List ℕ)) : List ArithmeticLeaf :=
  parents.flatMap (selectedArithmeticLeaves m selected)

theorem selectedArithmeticCover_total (m : ℕ) (selected : Finset (List ℕ))
    (parents : List (List ℕ)) :
    ((selectedArithmeticCover m selected parents).map ArithmeticLeaf.charge).sum =
      totalOver m selected parents := by
  induction parents with
  | nil => simp [selectedArithmeticCover, totalOver]
  | cons t ts ih =>
    simp only [selectedArithmeticCover, List.flatMap_cons, List.map_append, List.sum_append]
    rw [selectedArithmeticLeaves_total]
    change selectedCharge m selected t +
      ((selectedArithmeticCover m selected ts).map ArithmeticLeaf.charge).sum = _
    rw [ih]
    rfl

theorem selectedArithmeticCover_covers_parent (m r : ℕ) (hm : 0 < m)
    (selected : Finset (List ℕ)) (parents : List (List ℕ))
    (t : List ℕ) (htmem : t ∈ parents) (ht : t.length = r)
    (x : Fin r → ℝ) (hx : x ∈ halfOpenProjectionCell m r t) :
    ∃ a ∈ selectedArithmeticCover m selected parents,
      x ∈ halfOpenProjectionCell a.mesh r a.index := by
  obtain ⟨a, ha, hxa⟩ := selectedArithmeticLeaves_cover m r hm selected t ht x hx
  exact ⟨a, List.mem_flatMap.mpr ⟨t, htmem, ha⟩, hxa⟩

/-- Any positive-charge cell has the actual strict budget. This is checked
at the leaf's own mesh, rather than incorrectly inherited from its parent. -/
theorem cellCharge_pos_strict_budget (m : ℕ) (t : List ℕ)
    (hc : 0 < cellCharge m t) : t.sum + t.getLastD 0 < m := by
  unfold cellCharge at hc
  dsimp only at hc
  split_ifs at hc with hbad
  · simp at hc
  · have hgap : (cellBounds m t).lastLow < (cellBounds m t).lastHigh := by
      by_contra h
      exact hbad (Or.inr (Or.inl (Nat.le_of_not_gt h)))
    have hlast : t.getLastD 0 ≤ (cellBounds m t).lastLow := by
      exact le_max_left _ _
    simp only [cellBounds] at hgap hlast
    omega

end GoldbachChowla.Certificate
