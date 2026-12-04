import GoldbachChowla.Certificate.GridFiveBase
import GoldbachChowla.Certificate.FastCheckerThree
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Actual three-coordinate checker sums. Padded slices are upper bounds
because every extra summand is a natural number; no external total is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def selectedThreeAll : Finset (List ℕ) := (enumerateParents 3 4096).toFinset

def gridFastCellThree (n : ℕ) (t : List ℕ) : ℕ :=
  match t with
  | [a, b] => fastCellChargeThree n a b
  | _ => cellCharge n t

theorem gridFastCellThree_eq (n : ℕ) (t : List ℕ) : gridFastCellThree n t = cellCharge n t := by
  cases t with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t =>
      cases t with
      | nil => exact (cellCharge_three_eq_fast n a b).symm
      | cons c t => rfl

def gridFastRefinedThree (n : ℕ) (t : List ℕ) : ℕ :=
  min (gridFastCellThree n t) (((children t).map (gridFastCellThree (2*n))).sum)

theorem gridFastRefinedThree_eq (n : ℕ) (t : List ℕ) :
    gridFastRefinedThree n t = refinedCharge n t := by
  have hfun : gridFastCellThree (2*n) = cellCharge (2*n) := funext (gridFastCellThree_eq (2*n))
  simp only [gridFastRefinedThree, refinedCharge, gridFastCellThree_eq, hfun]

def gridFastKernelThree (n : ℕ) (t : List ℕ) : ℕ :=
  if gridFastCellThree n t = 0 then 0 else gridFastRefinedThree n t

theorem kernelRefinedCharge_eq_fastThree (n : ℕ) (t : List ℕ) :
    kernelRefinedCharge n t = gridFastKernelThree n t := by
  simp only [kernelRefinedCharge, gridFastKernelThree, gridFastCellThree_eq,
    gridFastRefinedThree_eq]

def gridFastKernelSumThree (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, t => gridFastKernelThree n t
  | r+1, t =>
    if t.sum < n then
      ((gridBranchRange n r t).map (fun j => gridFastKernelSumThree n r (t ++ [j]))).sum
    else 0

theorem gridKernelSum_eq_fastThree (n r : ℕ) (t : List ℕ) :
    gridKernelSum n r t = gridFastKernelSumThree n r t := by
  induction r generalizing t with
  | zero => exact kernelRefinedCharge_eq_fastThree n t
  | succ r ih =>
    simp only [gridKernelSum, gridFastKernelSumThree]
    split_ifs
    · congr 1
      apply List.map_congr_left
      intro j _
      exact ih (t ++ [j])
    · rfl

def gridThreeSlice (a start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun b => gridFastKernelThree 4096 [a, b])).sum

theorem gridThreeSlice_add (a start m n : ℕ) :
    gridThreeSlice a start (m+n) =
      gridThreeSlice a start m + gridThreeSlice a (start+m) n := by
  unfold gridThreeSlice
  rw [← List.range'_append_1, List.map_append, List.sum_append]

theorem gridThreeSlice_mono (a start m n : ℕ) (h : m ≤ n) :
    gridThreeSlice a start m ≤ gridThreeSlice a start n := by
  exact ((List.range'_sublist_right.mpr h).map
    (fun b => gridFastKernelThree 4096 [a, b])).sum_le_sum (fun _ _ => Nat.zero_le _)

def gridThreePadded (a start : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => gridThreeSlice a start 256 + gridThreePadded a (start+256) q

theorem gridThreePadded_eq_slice (a start q : ℕ) :
    gridThreePadded a start q = gridThreeSlice a start (256*q) := by
  induction q generalizing start with
  | zero => simp [gridThreePadded, gridThreeSlice]
  | succ q ih =>
    rw [gridThreePadded, ih, ← gridThreeSlice_add]
    congr 1
    omega

theorem gridThree_row_eq (a : ℕ) (ha : a < 4096) :
    gridKernelSum 4096 1 [a] =
      gridThreeSlice a a ((4096-a-1)/2+1-a) := by
  rw [gridKernelSum_eq_fastThree]
  simp [gridFastKernelSumThree, gridThreeSlice, gridBranchRange, ha]

theorem gridThree_row_le_padded (a q : ℕ) (ha : a < 4096)
    (hcount : (4096-a-1)/2+1-a ≤ 256*q) :
    gridKernelSum 4096 1 [a] ≤ gridThreePadded a a q := by
  rw [gridThree_row_eq a ha, gridThreePadded_eq_slice]
  exact gridThreeSlice_mono a a _ _ hcount

theorem gridThree_forall₂_sum_le {A B : List ℕ} (h : List.Forall₂ (· ≤ ·) A B) :
    A.sum ≤ B.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih =>
    simpa only [List.sum_cons] using Nat.add_le_add hab ih

theorem checkedTotal_three_all_eq_tree :
    checkedTotal 3 4096 selectedThreeAll = gridKernelSum 4096 2 [] := by
  unfold checkedTotal selectedThreeAll
  rw [totalOver_all_selected]
  have hf : refinedCharge 4096 = kernelRefinedCharge 4096 :=
    funext (fun t => (kernelRefinedCharge_eq 4096 t).symm)
  rw [hf]
  exact enumerate_kernel_sum 4096 2 []

theorem gridThree_count_row (a : ℕ) :
    enumeratedParentCount 4096 1 [a] = (4096-a-1)/2+1-a := by
  by_cases ha : a < 4096
  · simp [enumeratedParentCount, ha]
  · have hle : 4096 ≤ a := by omega
    simp [enumeratedParentCount, ha, Nat.sub_eq_zero_of_le hle,
      Nat.sub_eq_zero_of_le (show 1 ≤ a by omega)]

theorem gridThree_parent_count : (enumerateParents 3 4096).length = 546987 := by
  rw [enumerateParents, enumerateAux_length_eq_count]
  change (((List.range' 512 854).map (fun a => enumeratedParentCount 4096 1 [a])).sum) = 546987
  simp_rw [gridThree_count_row]
  decide +kernel

end GoldbachChowla.Certificate
