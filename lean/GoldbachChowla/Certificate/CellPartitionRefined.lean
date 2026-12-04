import GoldbachChowla.Certificate.CellPartitionTotal
import GoldbachChowla.Certificate.ChildPartition

/-! Refinement soundness for the actual child enumerator and actual
integral. Every selection is sound because both terms of the checker's
minimum bound the same parent integral. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace GoldbachChowla.Certificate

theorem sum_toFinset_le_map_sum_nat {α : Type*} [DecidableEq α]
    (l : List α) (f : α → ℕ) : (∑ a ∈ l.toFinset, f a) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      omega
    · rw [Finset.sum_insert ha]
      exact Nat.add_le_add_left ih _

theorem real_sum_map_nat {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map (fun a => (f a : ℝ))).sum = ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

theorem integral_actualLoss_parent_le_childrenCharge (n r : ℕ)
    (hn : 8 ≤ n) (hr : 0 < r) (t : List ℕ) (ht : t.length = r) :
    (∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x) ≤
      (((children t).map (cellCharge (2*n))).sum : ℝ)/scale := by
  have hnpos : 0 < n := by omega
  have hnchild : 8 ≤ 2*n := by omega
  have hnchildpos : 0 < 2*n := by omega
  have hlength : ∀ u ∈ (children t).toFinset, u.length = r := by
    intro u hu
    exact (children_length t u (List.mem_toFinset.mp hu)).trans ht
  have hcover : halfOpenProjectionCell n r t ⊆
      ⋃ u ∈ (children t).toFinset, halfOpenProjectionCell (2*n) r u := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := halfOpenProjectionCell_children_cover n hnpos r t ht x hx
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hu, hxu⟩⟩
  have hmono : (∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x) ≤
      ∫ x in ⋃ u ∈ (children t).toFinset, halfOpenProjectionCell (2*n) r u,
        actualLossIntegrand r x := by
    apply setIntegral_mono_set (integrable_actualLossIntegrand r).integrableOn
    · exact Filter.Eventually.of_forall (actualLossIntegrand_nonneg_unconditional r)
    · exact Filter.Eventually.of_forall (fun x hx => hcover hx)
  have hparts : (∫ x in ⋃ u ∈ (children t).toFinset, halfOpenProjectionCell (2*n) r u,
        actualLossIntegrand r x) =
      ∑ u ∈ (children t).toFinset,
        ∫ x in halfOpenProjectionCell (2*n) r u, actualLossIntegrand r x := by
    apply integral_biUnion_finset
    · intro u _
      exact measurableSet_halfOpenProjectionCell (2*n) r u
    · intro u hu v hv hne
      exact halfOpenProjectionCell_disjoint (2*n) hnchildpos r u v
        (hlength u hu) (hlength v hv) hne
    · intro u _
      exact (integrable_actualLossIntegrand r).integrableOn
  have hsum := Finset.sum_le_sum (fun u hu =>
    integral_actualLoss_cell_le_charge_all (2*n) hnchild r hr u (hlength u hu))
  have hnat := sum_toFinset_le_map_sum_nat (children t) (cellCharge (2*n))
  have hreal : (∑ u ∈ (children t).toFinset, (cellCharge (2*n) u : ℝ)) ≤
      (((children t).map (cellCharge (2*n))).sum : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ _ := hmono
    _ = _ := hparts
    _ ≤ ∑ u ∈ (children t).toFinset, (cellCharge (2*n) u : ℝ)/scale := hsum
    _ = (∑ u ∈ (children t).toFinset, (cellCharge (2*n) u : ℝ))/scale :=
      (Finset.sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hreal (Nat.cast_nonneg scale)

theorem integral_actualLoss_cell_le_refinedCharge (n r : ℕ)
    (hn : 8 ≤ n) (hr : 0 < r) (t : List ℕ) (ht : t.length = r) :
    (∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x) ≤
      (refinedCharge n t : ℝ)/scale := by
  by_cases hmin : cellCharge n t ≤ ((children t).map (cellCharge (2*n))).sum
  · rw [refinedCharge, min_eq_left hmin]
    exact integral_actualLoss_cell_le_charge_all n hn r hr t ht
  · rw [refinedCharge, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hmin))]
    exact integral_actualLoss_parent_le_childrenCharge n r hn hr t ht

theorem integral_actualLoss_cell_le_selectedCharge (n r : ℕ)
    (hn : 8 ≤ n) (hr : 0 < r) (selected : Finset (List ℕ))
    (t : List ℕ) (ht : t.length = r) :
    (∫ x in halfOpenProjectionCell n r t, actualLossIntegrand r x) ≤
      (selectedCharge n selected t : ℝ)/scale := by
  by_cases hs : t ∈ selected
  · rw [selectedCharge, if_pos hs]
    exact integral_actualLoss_cell_le_refinedCharge n r hn hr t ht
  · rw [selectedCharge, if_neg hs]
    exact integral_actualLoss_cell_le_charge_all n hn r hr t ht

/-- The complete finite checker is sound for every chosen refinement set.
No recorded numerical row is used in this theorem. -/
theorem actualDensityLoss_le_checkedTotal (n r : ℕ) (hn : 8 ≤ n) (hr : 0 < r)
    (selected : Finset (List ℕ)) :
    actualDensityLoss r ≤ (checkedTotal (r+1) n selected : ℝ)/scale := by
  rw [actualDensityLoss_eq_sum_enumerated_cells n r (by omega) hr]
  have hsum := Finset.sum_le_sum (fun t ht =>
    integral_actualLoss_cell_le_selectedCharge n r hn hr selected t
      (by simpa using enumerateParents_length (r+1) n t (List.mem_toFinset.mp ht)))
  calc
    _ ≤ ∑ t ∈ (enumerateParents (r+1) n).toFinset,
        (selectedCharge n selected t : ℝ)/scale := hsum
    _ = (∑ t ∈ (enumerateParents (r+1) n).toFinset,
        (selectedCharge n selected t : ℝ))/scale := (Finset.sum_div _ _ _).symm
    _ = (checkedTotal (r+1) n selected : ℝ)/scale := by
      rw [List.sum_toFinset _ (enumerateParents_nodup (r+1) n), real_sum_map_nat]
      rfl

end GoldbachChowla.Certificate
