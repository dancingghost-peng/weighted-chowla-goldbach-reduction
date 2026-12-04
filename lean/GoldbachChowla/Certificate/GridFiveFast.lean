import GoldbachChowla.Certificate.GridFiveBase
import GoldbachChowla.Certificate.FastCheckerFive

/-! The proved scalar checker is extended to the actual child-refinement
and enumeration sums, without changing any integer-checker definition. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def gridFastCellFive (n : ℕ) (t : List ℕ) : ℕ :=
  match t with
  | [a, b, c, d] => fastCellChargeFive n a b c d
  | _ => cellCharge n t

theorem gridFastCellFive_eq (n : ℕ) (t : List ℕ) : gridFastCellFive n t = cellCharge n t := by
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
        | nil => rfl
        | cons d t =>
          cases t with
          | nil => exact (cellCharge_five_eq_fast n a b c d).symm
          | cons e t => rfl

def gridFastRefinedFive (n : ℕ) (t : List ℕ) : ℕ :=
  min (gridFastCellFive n t) (((children t).map (gridFastCellFive (2*n))).sum)

theorem gridFastRefinedFive_eq (n : ℕ) (t : List ℕ) :
    gridFastRefinedFive n t = refinedCharge n t := by
  have hfun : gridFastCellFive (2*n) = cellCharge (2*n) := funext (gridFastCellFive_eq (2*n))
  simp only [gridFastRefinedFive, refinedCharge, gridFastCellFive_eq, hfun]

def gridFastKernelFive (n : ℕ) (t : List ℕ) : ℕ :=
  if gridFastCellFive n t = 0 then 0 else gridFastRefinedFive n t

theorem kernelRefinedCharge_eq_fastFive (n : ℕ) (t : List ℕ) :
    kernelRefinedCharge n t = gridFastKernelFive n t := by
  simp only [kernelRefinedCharge, gridFastKernelFive, gridFastCellFive_eq, gridFastRefinedFive_eq]

def gridFastKernelSum (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, t => gridFastKernelFive n t
  | r+1, t =>
    if t.sum < n then
      ((gridBranchRange n r t).map (fun j => gridFastKernelSum n r (t ++ [j]))).sum
    else 0

theorem gridKernelSum_eq_fastFive (n r : ℕ) (t : List ℕ) :
    gridKernelSum n r t = gridFastKernelSum n r t := by
  induction r generalizing t with
  | zero => exact kernelRefinedCharge_eq_fastFive n t
  | succ r ih =>
    simp only [gridKernelSum, gridFastKernelSum]
    split_ifs
    · congr 1
      apply List.map_congr_left
      intro j _
      exact ih (t ++ [j])
    · rfl

end GoldbachChowla.Certificate
