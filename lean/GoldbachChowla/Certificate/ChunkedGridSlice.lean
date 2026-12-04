import GoldbachChowla.Certificate.ChunkedGrid

/-! Skip entire enumerator branches using their proved counts. This computes
the same `drop`/`take` slice without constructing the skipped flat list. -/
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def sliceBranches {ι α : Type*} (size : ι → ℕ) (slice : ι → ℕ → ℕ → List α) :
    List ι → ℕ → ℕ → List α
  | [], _, _ => []
  | i :: rest, skip, count =>
    if count = 0 then []
    else if size i ≤ skip then sliceBranches size slice rest (skip-size i) count
    else slice i skip count ++ sliceBranches size slice rest 0 (count-(size i-skip))

theorem sliceBranches_eq {ι α : Type*} (size : ι → ℕ)
    (slice : ι → ℕ → ℕ → List α) (full : ι → List α) (L : List ι)
    (hs : ∀ i ∈ L, size i = (full i).length)
    (hc : ∀ i ∈ L, ∀ d k, slice i d k = ((full i).drop d).take k)
    (skip count : ℕ) :
    sliceBranches size slice L skip count = ((L.flatMap full).drop skip).take count := by
  induction L generalizing skip count with
  | nil => simp [sliceBranches]
  | cons i L ih =>
    have hsi := hs i (by simp)
    have hst : ∀ j ∈ L, size j = (full j).length := fun j hj => hs j (by simp [hj])
    have hct : ∀ j ∈ L, ∀ d k, slice j d k = ((full j).drop d).take k :=
      fun j hj => hc j (by simp [hj])
    rw [sliceBranches]
    by_cases hz : count = 0
    · simp [hz]
    rw [if_neg hz]
    by_cases hskip : size i ≤ skip
    · rw [if_pos hskip, ih hst hct]
      simp only [List.flatMap_cons, List.drop_append,
        List.drop_of_length_le (hsi ▸ hskip), List.nil_append, ← hsi]
    · have hlt : skip < (full i).length := by omega
      rw [if_neg hskip, hc i (by simp), ih hst hct]
      simp only [List.flatMap_cons, List.drop_append_of_le_length hlt.le,
        List.take_append, List.length_drop, List.drop_zero, hsi]

def enumeratedParentSlice (n : ℕ) : ℕ → List ℕ → ℕ → ℕ → List (List ℕ)
  | 0, t, skip, count => ([t].drop skip).take count
  | r+1, t, skip, count =>
    if t.sum < n then
      let first := t.getLastD (n/8)
      let upper := (n-t.sum-1)/(r+2)
      sliceBranches (fun j => enumeratedParentCount n r (t ++ [j]))
        (fun j => enumeratedParentSlice n r (t ++ [j]))
        (List.range' first (upper+1-first)) skip count
    else []

theorem enumeratedParentSlice_eq (n r : ℕ) (t : List ℕ) (skip count : ℕ) :
    enumeratedParentSlice n r t skip count =
      ((enumerateAux n r t).drop skip).take count := by
  induction r generalizing t skip count with
  | zero => rfl
  | succ r ih =>
    simp only [enumeratedParentSlice, enumerateAux]
    split_ifs
    · apply sliceBranches_eq
      · intro j _
        exact (enumerateAux_length_eq_count n r (t ++ [j])).symm
      · intro j _ d k
        exact ih (t ++ [j]) d k
    · simp

theorem fiveParentChunk_eq_slice (block : ℕ) :
    fiveParentChunk block = enumeratedParentSlice 256 4 [] (32*block) 32 :=
  (enumeratedParentSlice_eq 256 4 [] (32*block) 32).symm

end GoldbachChowla.Certificate
