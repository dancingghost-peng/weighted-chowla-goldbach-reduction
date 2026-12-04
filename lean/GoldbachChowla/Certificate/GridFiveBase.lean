import GoldbachChowla.Certificate.ChunkedGrid

/-! A sum over the actual integer enumerator, evaluated branch by branch.
The identity below avoids flattening all parents before summing charges. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def gridBranchRange (n r : ℕ) (t : List ℕ) : List ℕ :=
  let first := t.getLastD (n/8)
  let upper := (n-t.sum-1)/(r+2)
  List.range' first (upper+1-first)

def gridKernelSum (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, t => kernelRefinedCharge n t
  | r+1, t =>
    if t.sum < n then
      ((gridBranchRange n r t).map (fun j => gridKernelSum n r (t ++ [j]))).sum
    else 0

private theorem sum_map_flatMap {α β : Type*} (L : List α)
    (g : α → List β) (f : β → ℕ) :
    ((L.flatMap g).map f).sum = (L.map (fun a => ((g a).map f).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

theorem enumerate_kernel_sum (n r : ℕ) (t : List ℕ) :
    ((enumerateAux n r t).map (kernelRefinedCharge n)).sum = gridKernelSum n r t := by
  induction r generalizing t with
  | zero => simp [enumerateAux, gridKernelSum]
  | succ r ih =>
    simp only [enumerateAux, gridKernelSum]
    split_ifs
    · rw [sum_map_flatMap]
      simp only [ih, gridBranchRange]
    · rfl

theorem gridKernelSum_step (n r : ℕ) (t : List ℕ) (ht : t.sum < n) :
    gridKernelSum n (r+1) t =
      ((gridBranchRange n r t).map (fun j => gridKernelSum n r (t ++ [j]))).sum := by
  simp only [gridKernelSum, if_pos ht]

theorem checkedTotal_five_all_eq_tree :
    checkedTotal 5 256 selectedFiveAll = gridKernelSum 256 4 [] := by
  unfold checkedTotal selectedFiveAll
  rw [totalOver_all_selected]
  have hf : refinedCharge 256 = kernelRefinedCharge 256 :=
    funext (fun t => (kernelRefinedCharge_eq 256 t).symm)
  rw [hf]
  exact enumerate_kernel_sum 256 4 []

end GoldbachChowla.Certificate
