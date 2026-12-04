import GoldbachChowla.Certificate.GridThreeBase

/-! A proved base-charge upper bound for every actual refined summand. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def gridThreeBaseSlice (a start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun b => fastCellChargeThree 4096 a b)).sum

theorem gridThreeKernel_le_base (a b : ℕ) :
    gridFastKernelThree 4096 [a, b] ≤ fastCellChargeThree 4096 a b := by
  calc
    _ = kernelRefinedCharge 4096 [a, b] :=
      (kernelRefinedCharge_eq_fastThree 4096 [a, b]).symm
    _ = refinedCharge 4096 [a, b] := kernelRefinedCharge_eq 4096 [a, b]
    _ ≤ cellCharge 4096 [a, b] := min_le_left _ _
    _ = _ := cellCharge_three_eq_fast 4096 a b

private theorem gridThree_map_sum_mono (L : List ℕ) (f g : ℕ → ℕ)
    (h : ∀ i ∈ L, f i ≤ g i) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    simpa only [List.map_cons, List.sum_cons] using
      Nat.add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem gridThreeSlice_le_base (a start count : ℕ) :
    gridThreeSlice a start count ≤ gridThreeBaseSlice a start count :=
  gridThree_map_sum_mono (List.range' start count) _ _
    (fun b _ => gridThreeKernel_le_base a b)

end GoldbachChowla.Certificate
