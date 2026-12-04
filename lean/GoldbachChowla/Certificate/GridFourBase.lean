import GoldbachChowla.Certificate.GridFiveBase
import GoldbachChowla.Certificate.FastCheckerFour

/-! The actual four-coordinate row, with a proved fast scalar evaluator
and a count that avoids constructing the terminal parent lists. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def selectedFourAll : Finset (List ℕ) := (enumerateParents 4 1024).toFinset

def gridFastCellFour (n : ℕ) (t : List ℕ) : ℕ :=
  match t with
  | [a, b, c] => fastCellChargeFour n a b c
  | _ => cellCharge n t

theorem gridFastCellFour_eq (n : ℕ) (t : List ℕ) : gridFastCellFour n t = cellCharge n t := by
  cases t with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t =>
      cases t with
      | nil => rfl
      | cons c t =>
        cases t with
        | nil => exact (cellCharge_four_eq_fast n a b c).symm
        | cons d t => rfl

def gridFastRefinedFour (n : ℕ) (t : List ℕ) : ℕ :=
  min (gridFastCellFour n t) (((children t).map (gridFastCellFour (2*n))).sum)

theorem gridFastRefinedFour_eq (n : ℕ) (t : List ℕ) :
    gridFastRefinedFour n t = refinedCharge n t := by
  have hfun : gridFastCellFour (2*n) = cellCharge (2*n) := funext (gridFastCellFour_eq (2*n))
  simp only [gridFastRefinedFour, refinedCharge, gridFastCellFour_eq, hfun]

def gridFastKernelFour (n : ℕ) (t : List ℕ) : ℕ :=
  if gridFastCellFour n t = 0 then 0 else gridFastRefinedFour n t

theorem kernelRefinedCharge_eq_fastFour (n : ℕ) (t : List ℕ) :
    kernelRefinedCharge n t = gridFastKernelFour n t := by
  simp only [kernelRefinedCharge, gridFastKernelFour, gridFastCellFour_eq, gridFastRefinedFour_eq]

def gridFastKernelSumFour (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, t => gridFastKernelFour n t
  | r+1, t =>
    if t.sum < n then
      ((gridBranchRange n r t).map (fun j => gridFastKernelSumFour n r (t ++ [j]))).sum
    else 0

theorem gridKernelSum_eq_fastFour (n r : ℕ) (t : List ℕ) :
    gridKernelSum n r t = gridFastKernelSumFour n r t := by
  induction r generalizing t with
  | zero => exact kernelRefinedCharge_eq_fastFour n t
  | succ r ih =>
    simp only [gridKernelSum, gridFastKernelSumFour]
    split_ifs
    · congr 1
      apply List.map_congr_left
      intro j _
      exact ih (t ++ [j])
    · rfl

theorem checkedTotal_four_all_eq_tree :
    checkedTotal 4 1024 selectedFourAll = gridKernelSum 1024 3 [] := by
  unfold checkedTotal selectedFourAll
  rw [totalOver_all_selected]
  have hf : refinedCharge 1024 = kernelRefinedCharge 1024 :=
    funext (fun t => (kernelRefinedCharge_eq 1024 t).symm)
  rw [hf]
  exact enumerate_kernel_sum 1024 3 []

def gridFastParentCount (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | 1, t => if t.sum < n then (n-t.sum-1)/2+1-t.getLastD (n/8) else 0
  | r+2, t =>
    if t.sum < n then
      ((gridBranchRange n (r+1) t).map
        (fun j => gridFastParentCount n (r+1) (t ++ [j]))).sum
    else 0

theorem enumeratedParentCount_eq_fast (n r : ℕ) (t : List ℕ) :
    enumeratedParentCount n r t = gridFastParentCount n r t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero =>
      simp only [enumeratedParentCount, gridFastParentCount]
      split_ifs
      · rw [List.map_const', List.sum_replicate]
        simp
      · rfl
    | succ r =>
      change (if t.sum < n then
        ((gridBranchRange n (r+1) t).map
          (fun j => enumeratedParentCount n (r+1) (t ++ [j]))).sum else 0) =
        (if t.sum < n then
        ((gridBranchRange n (r+1) t).map
          (fun j => gridFastParentCount n (r+1) (t ++ [j]))).sum else 0)
      split_ifs
      · congr 1
        apply List.map_congr_left
        intro j _
        exact ih (t ++ [j])
      · rfl

theorem four_parent_count : (enumerateParents 4 1024).length = 954041 := by
  rw [enumerateParents, enumerateAux_length_eq_count, enumeratedParentCount_eq_fast]
  decide +kernel

end GoldbachChowla.Certificate
