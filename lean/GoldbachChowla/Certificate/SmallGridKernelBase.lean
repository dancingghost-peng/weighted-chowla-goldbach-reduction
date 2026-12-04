import GoldbachChowla.Certificate.IntegerChecker

/-! Generic eight-parent kernel chunks for the unchanged two small rows. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def selectedSevenAll : Finset (List ℕ) := (enumerateParents 7 128).toFinset

theorem totalOver_all_selected (n : ℕ) (parents : List (List ℕ)) :
    totalOver n parents.toFinset parents = (parents.map (refinedCharge n)).sum := by
  unfold totalOver
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [selectedCharge, if_pos (List.mem_toFinset.mpr ht)]

def kernelRefinedCharge (n : ℕ) (t : List ℕ) : ℕ :=
  if cellCharge n t = 0 then 0 else refinedCharge n t

theorem kernelRefinedCharge_eq (n : ℕ) (t : List ℕ) :
    kernelRefinedCharge n t = refinedCharge n t := by
  unfold kernelRefinedCharge
  split
  · rename_i hz
    simp [refinedCharge, hz]
  · rfl

theorem seven_parent_count : (enumerateParents 7 128).length = 131 := by
  decide +kernel

def selectedSixAll : Finset (List ℕ) := (enumerateParents 6 128).toFinset

theorem six_parent_count : (enumerateParents 6 128).length = 1360 := by
  decide +kernel

def smallKernelChunkSum (k n width block : ℕ) : ℕ :=
  ((((enumerateParents k n).drop (width*block)).take width).map (kernelRefinedCharge n)).sum

theorem map_chunk_sums_eq_take {α : Type*} (L : List α) (f : α → ℕ) (w B : ℕ) :
    ((List.range B).map (fun b => (((L.drop (w*b)).take w).map f).sum)).sum =
      ((L.take (w*B)).map f).sum := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih,
      Nat.mul_succ, List.take_add, List.map_append, List.sum_append]

theorem smallKernelChunkSums_eq_total (k n width blocks : ℕ)
    (h : (enumerateParents k n).length ≤ width*blocks) :
    ((List.range blocks).map (smallKernelChunkSum k n width)).sum =
      ((enumerateParents k n).map (kernelRefinedCharge n)).sum := by
  have hf : smallKernelChunkSum k n width =
      (fun b => ((((enumerateParents k n).drop (width*b)).take width).map
        (kernelRefinedCharge n)).sum) := by
    funext b
    rfl
  rw [hf, map_chunk_sums_eq_take, List.take_of_length_le h]

theorem smallKernel_forall₂_sum_eq {L R : List ℕ} (h : List.Forall₂ (· = ·) L R) :
    L.sum = R.sum := by
  induction h with
  | nil => rfl
  | @cons a b l r hab h ih =>
    simp only [List.sum_cons,hab,ih]

end GoldbachChowla.Certificate
