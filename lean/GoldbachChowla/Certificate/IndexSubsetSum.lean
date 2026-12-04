import GoldbachChowla.Certificate.CellGeometry
import Mathlib.Data.List.Sublists

/-! The finite subset sum is indexed by positions. Equal coordinate values
are not deduplicated when passing from list sublists to a finite powerset. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla.Certificate

def indexListSet {n : ℕ} (l : List (Fin n)) : Finset ℕ :=
  l.toFinset.image Fin.val

theorem mem_indexListSet {n : ℕ} (l : List (Fin n)) (i : Fin n) :
    (i : ℕ) ∈ indexListSet l ↔ i ∈ l := by
  classical
  simp only [indexListSet, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨j, hj, hji⟩
    exact Fin.val_injective hji ▸ hj
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem indexListSet_subset_range {n : ℕ} (l : List (Fin n)) :
    indexListSet l ⊆ Finset.range n := by
  classical
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr j.isLt

theorem indexListSet_selectedFinIndices (U : List ℝ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range U.length) :
    indexListSet (selectedFinIndices U s) = s := by
  classical
  apply Finset.Subset.antisymm
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (mem_selectedFinIndices U s j).mp (List.mem_toFinset.mp hj)
  · intro i hi
    let j : Fin U.length := ⟨i, Finset.mem_range.mp (hs hi)⟩
    exact (mem_indexListSet (selectedFinIndices U s) j).mpr
      ((mem_selectedFinIndices U s j).mpr hi)

theorem selectedFinIndices_indexListSet (U : List ℝ) (l : List (Fin U.length))
    (hl : l.Sublist (List.finRange U.length)) :
    selectedFinIndices U (indexListSet l) = l := by
  classical
  have hsel : (selectedFinIndices U (indexListSet l)).Sublist
      (List.finRange U.length) := List.filter_sublist
  apply ((List.nodup_finRange U.length).perm_iff_eq_of_sublist hsel hl).mp
  apply (List.perm_ext_iff_of_nodup (selectedFinIndices_nodup U _)
    ((List.nodup_finRange U.length).sublist hl)).mpr
  intro i
  rw [mem_selectedFinIndices, mem_indexListSet]

/-- The powerset representation preserves all index selections, even if
several positions contain the same real coordinate. -/
theorem indexSubsetSum_eq_powerset (U : List ℝ) :
    indexSubsetSum U = ∑ s ∈ (Finset.range U.length).powerset,
      explicitWeight (indexSelection U s) := by
  classical
  have hrepr : U.sublists.map explicitWeight =
      (List.finRange U.length).sublists.map
        (fun l => explicitWeight (l.map U.get)) := by
    have hU : (List.finRange U.length).map U.get = U := by
      rw [← List.ofFn_eq_map, List.ofFn_get]
    conv_lhs => rw [← hU]
    rw [List.sublists_map, List.map_map]
    rfl
  unfold indexSubsetSum
  rw [hrepr, ← List.sum_toFinset
    (fun l => explicitWeight (l.map U.get))
    ((List.nodup_finRange U.length).sublists)]
  apply Finset.sum_bij (fun l _ => indexListSet l)
  · intro l _
    exact Finset.mem_powerset.mpr (indexListSet_subset_range l)
  · intro l hl m hm heq
    have hl' := List.mem_sublists.mp (List.mem_toFinset.mp hl)
    have hm' := List.mem_sublists.mp (List.mem_toFinset.mp hm)
    rw [← selectedFinIndices_indexListSet U l hl',
      ← selectedFinIndices_indexListSet U m hm', heq]
  · intro s hs
    refine ⟨selectedFinIndices U s, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_sublists.mpr List.filter_sublist)
    · exact indexListSet_selectedFinIndices U s (Finset.mem_powerset.mp hs)
  · intro l hl
    have hl' := List.mem_sublists.mp (List.mem_toFinset.mp hl)
    rw [indexSelection, selectedFinIndices_indexListSet U l hl']

end GoldbachChowla.Certificate
