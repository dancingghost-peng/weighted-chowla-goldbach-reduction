import GoldbachChowla.Certificate.GridFourBase

/-! A rigorous computational shortcut: every remaining parent is still
counted, while its original charge bounds its optional refinement minimum. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

private theorem sum_map_le_nat {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem kernelRefinedCharge_le_fastCellFour (n : ℕ) (t : List ℕ) :
    kernelRefinedCharge n t ≤ gridFastCellFour n t := by
  rw [gridFastCellFour_eq, kernelRefinedCharge_eq]
  exact Nat.min_le_left _ _

def gridFastBaseLeafFour (n : ℕ) (t : List ℕ) : ℕ :=
  if t.sum < n then
    ((gridBranchRange n 0 t).map (fun j => gridFastCellFour n (t ++ [j]))).sum
  else 0

theorem gridKernelSum_leaf_le_baseFour (n : ℕ) (t : List ℕ) :
    gridKernelSum n 1 t ≤ gridFastBaseLeafFour n t := by
  change (if t.sum < n then
    ((gridBranchRange n 0 t).map (fun j => kernelRefinedCharge n (t ++ [j]))).sum
    else 0) ≤ gridFastBaseLeafFour n t
  unfold gridFastBaseLeafFour
  split_ifs
  · apply sum_map_le_nat
    intro j _
    exact kernelRefinedCharge_le_fastCellFour n (t ++ [j])
  · exact le_rfl

end GoldbachChowla.Certificate
