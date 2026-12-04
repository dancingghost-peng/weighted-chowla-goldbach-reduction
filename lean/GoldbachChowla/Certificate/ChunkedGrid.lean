import GoldbachChowla.Certificate.SmallGrid

/-! Kernel-only chunking of the five-factor mesh row. External arithmetic
may suggest numeral witnesses, but each asserted result is kernel checked. -/
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def selectedFiveAll : Finset (List ℕ) := (enumerateParents 5 256).toFinset

def fiveParentChunk (block : ℕ) : List (List ℕ) :=
  ((enumerateParents 5 256).drop (32*block)).take 32

def fiveChunkSum (block : ℕ) : ℕ :=
  ((fiveParentChunk block).map (kernelRefinedCharge 256)).sum

def enumeratedParentCount (n : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | r+1, t =>
    if t.sum < n then
      let first := t.getLastD (n/8)
      let upper := (n-t.sum-1)/(r+2)
      ((List.range' first (upper+1-first)).map
        (fun j => enumeratedParentCount n r (t ++ [j]))).sum
    else 0

theorem enumerateAux_length_eq_count (n r : ℕ) (t : List ℕ) :
    (enumerateAux n r t).length = enumeratedParentCount n r t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    simp only [enumerateAux, enumeratedParentCount]
    split_ifs
    · simp only [List.length_flatMap, ih]
    · rfl

theorem five_parent_count : (enumerateParents 5 256).length = 38225 := by
  rw [enumerateParents, enumerateAux_length_eq_count]
  decide +kernel

end GoldbachChowla.Certificate
