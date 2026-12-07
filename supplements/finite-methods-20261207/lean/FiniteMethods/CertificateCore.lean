import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Init
import Std.Data.HashMap

namespace ShapeCertificates

abbrev Shape := List ℕ

/-- Enumerates descending profiles, with a fuel bound on the number of parts. -/
def boundedProfiles : ℕ → ℕ → ℕ → List Shape
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, largest =>
    if n = 0 then [[]] else
    (List.range (min n largest)).reverse.flatMap fun j =>
      (boundedProfiles fuel (n - (j + 1)) (j + 1)).map ((j + 1) :: ·)

def profiles (n : ℕ) : List Shape := boundedProfiles n n n

def weight (s : Shape) : ℚ :=
  1 / ((s.eraseDups.map fun k => k ^ s.count k * (s.count k).factorial).prod : ℚ)

def joined (s t : Shape) : Shape := (s ++ t).mergeSort (fun a b => a ≥ b)

structure Bounds where
  lo : ℚ
  hi : ℚ

def point (x : ℚ) : Bounds := ⟨x, x⟩
def plus (x y : Bounds) : Bounds := ⟨x.lo + y.lo, x.hi + y.hi⟩
def minus (x y : Bounds) : Bounds := ⟨x.lo - y.hi, x.hi - y.lo⟩
def times (x y : Bounds) : Bounds :=
  let a := x.lo * y.lo
  let b := x.lo * y.hi
  let c := x.hi * y.lo
  let d := x.hi * y.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩

def series (n : ℕ) (x : ℚ) : ℚ :=
  ((List.range (n + 1)).map fun j => (-x) ^ j / (j.factorial : ℚ)).sum

def expNeg (x : ℚ) : Bounds := ⟨series 19 x, series 18 x⟩

def objectiveCoeffs (n : ℕ) (ss : List Shape) : List Bounds :=
  let base := plus (point 1) (expNeg (1 / 4))
  let a := times base base
  let aa := times a a
  let c : Bounds := ⟨16 / aa.hi, 16 / aa.lo⟩
  ss.map fun s =>
    let kernel (m : ℕ) := s.foldl (fun v (k : ℕ) =>
      times v (minus (point 1) (expNeg ((k : ℚ) / ((m * n : ℕ) : ℚ))))) (point 1)
    times (point ((n : ℚ) * weight s)) (times c (minus (times a (kernel 2)) (kernel 1)))

def rows (n : ℕ) : List (List (Shape × ℚ)) :=
  (List.range (n / 2 + 1)).flatMap fun k =>
    (profiles k).map fun s => (profiles (n - k)).map fun t => (joined s t, weight t)

def mass (witness : List (Shape × ℚ)) (s : Shape) : ℚ :=
  (witness.lookup s).getD 0

def cap (s : Shape) : ℚ := if s.length = 1 then 0 else 4

def roundedLower (g : Bounds) : ℚ :=
  let grid : ℚ := 10000000000000000
  ((g.lo * grid).floor : ℚ) / grid

def addRow (acc : Std.HashMap Shape ℚ) (row : List (Shape × ℚ)) (y : ℚ) :
    Std.HashMap Shape ℚ :=
  row.foldl (fun mp (s, v) => mp.insert s (mp.getD s 0 + y * v)) acc

def verify (n : ℕ) (witness : List (Shape × ℚ)) (dual : List ℚ) (gap : ℚ) : Bool :=
  let ss := profiles n
  let rr := rows n
  let g := objectiveCoeffs n ss
  let primal := (ss.zip g).foldl
    (fun v (s, c) => plus v (times (point (mass witness s)) c)) (point 0)
  let even := (ss.zip g).foldl
    (fun v (s, c) => if s.length % 2 = 0 then plus v (times (point 2) c) else v) (point 0)
  let transpose := (rr.zip dual).foldl (fun acc (row, y) => addRow acc row y) ∅
  let lower := dual.sum - ((ss.zip g).map fun (s, c) =>
    cap s * max 0 (transpose.getD s 0 - roundedLower c)).sum
  dual.length == rr.length &&
    ss.all (fun s => decide (0 ≤ mass witness s ∧ mass witness s ≤ cap s)) &&
    rr.all (fun row => ((row.map fun (s, c) => c * mass witness s).sum) == 1) &&
    decide (primal.hi < even.lo ∧ lower ≤ primal.hi ∧ primal.hi - lower < gap)

end ShapeCertificates
