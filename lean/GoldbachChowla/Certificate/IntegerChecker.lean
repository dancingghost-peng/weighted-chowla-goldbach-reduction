import GoldbachChowla.Basic.Arithmetic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-! Computable integer part of Appendix A. Soundness for the actual integrals
is a separate proof obligation; the recorded five rows are not assumed here. -/
set_option autoImplicit false
open scoped BigOperators

namespace GoldbachChowla.Certificate

def scale : ℕ := 10^14

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem ceilDiv_bound (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have hd := Nat.div_add_mod (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  have hs : a+b-1+1 = a+b := by omega
  unfold ceilDiv
  nlinarith

theorem ceilDiv_ratio_bound (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr
  exact_mod_cast ceilDiv_bound a b hb

structure CellBounds where
  lows : List ℕ
  highs : List ℕ
  lastLow : ℕ
  lastHigh : ℕ

def cellBounds (n : ℕ) (t : List ℕ) : CellBounds :=
  let hi := n-t.sum
  let lo := max (t.getLastD 0) (hi-t.length)
  ⟨t ++ [lo], t.map (·+1) ++ [hi], lo, hi⟩

def properSubsets (k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range k).powerset.filter (fun s => s.Nonempty ∧ s.card < k)

def subsetBound (a : List ℕ) (s : Finset ℕ) : ℕ := ∑ i ∈ s, a.getD i 0

def rejected (n : ℕ) (b : CellBounds) : Bool :=
  decide (((properSubsets b.lows.length).filter (fun s =>
    7*n ≤ 16*subsetBound b.lows s ∧ 16*subsetBound b.highs s ≤ 9*n)).Nonempty)

def singletonCount (n : ℕ) (b : CellBounds) : ℕ :=
  ((properSubsets b.lows.length).filter (fun s =>
    s.card = 1 ∧ 16*subsetBound b.lows s < 7*n)).card

def tripleCount (n : ℕ) (b : CellBounds) : ℕ :=
  ((properSubsets b.lows.length).filter (fun s =>
    s.card = 3 ∧ 16*subsetBound b.lows s < 7*n)).card

def pairCredit (n : ℕ) (b : CellBounds) : ℕ :=
  ∑ s ∈ properSubsets b.lows.length,
    if s.card = 2 ∧ 16*subsetBound b.highs s ≤ 7*n then
      if (s.filter (fun i => n ≤ 4*b.lows.getD i 0)).Nonempty then 5 else 2
    else 0

def rawCharge (n : ℕ) (b : CellBounds) : ℤ :=
  5*((singletonCount n b : ℤ)-1) - (pairCredit n b : ℤ) + 16*tripleCount n b

def cappedCharge (n : ℕ) (b : CellBounds) : ℕ :=
  let m := (rawCharge n b).toNat
  if b.lows.length = 3 then min m (if 9*n ≤ 16*b.lastLow then 3 else 10)
  else if b.lows.length = 4 then min m (if 16*b.lastHigh ≤ 9*n then 9 else 20)
  else m

def cellCharge (n : ℕ) (t : List ℕ) : ℕ :=
  let b := cellBounds n t
  if ¬ t.Pairwise (· ≤ ·) ∨ b.lastHigh ≤ b.lastLow ∨ rejected n b then 0
  else ceilDiv (scale*n*cappedCharge n b) (5*b.lows.prod)

/-- The dependent last coordinate explains the extra 2 in the recursion. -/
def enumerateAux (n : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, t => [t]
  | r+1, t =>
    if t.sum < n then
      let first := t.getLastD (n/8)
      let upper := (n-t.sum-1)/(r+2)
      (List.range' first (upper+1-first)).flatMap
        (fun j => enumerateAux n r (t ++ [j]))
    else []

def enumerateParents (k n : ℕ) : List (List ℕ) := enumerateAux n (k-1) []

def binaryVectors : ℕ → List (List Bool)
  | 0 => [[]]
  | r+1 => (binaryVectors r).flatMap (fun t => [false::t, true::t])

def children (t : List ℕ) : List (List ℕ) :=
  (binaryVectors t.length).map (fun bits =>
    List.zipWith (fun a b => 2*a + if b then 1 else 0) t bits)

def refinedCharge (n : ℕ) (t : List ℕ) : ℕ :=
  min (cellCharge n t) (((children t).map (cellCharge (2*n))).sum)

def selectedCharge (n : ℕ) (selected : Finset (List ℕ)) (t : List ℕ) : ℕ :=
  if t ∈ selected then refinedCharge n t else cellCharge n t

def totalOver (n : ℕ) (selected : Finset (List ℕ)) (parents : List (List ℕ)) : ℕ :=
  (parents.map (selectedCharge n selected)).sum

def checkedTotal (k n : ℕ) (selected : Finset (List ℕ)) : ℕ :=
  totalOver n selected (enumerateParents k n)

theorem selectedCharge_le_parent (n : ℕ) (selected : Finset (List ℕ)) (t : List ℕ) :
    selectedCharge n selected t ≤ cellCharge n t := by
  unfold selectedCharge
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem totalOver_le_base (n : ℕ) (selected : Finset (List ℕ)) (parents : List (List ℕ)) :
    totalOver n selected parents ≤ (parents.map (cellCharge n)).sum := by
  induction parents with
  | nil => simp [totalOver]
  | cons t ts ih =>
    simp only [totalOver, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (selectedCharge_le_parent n selected t) ih

/-- Algebraic refinement soundness: the integral estimates must be supplied
by the separate geometric proof. This does not assert those estimates. -/
theorem minimum_preserves_upper (I p c : ℝ) (hp : I ≤ p) (hc : I ≤ c) :
    I ≤ min p c := le_min hp hc

end GoldbachChowla.Certificate
