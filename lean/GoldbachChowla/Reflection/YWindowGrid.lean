import GoldbachChowla.Reflection.YWindowJointCaps

/-! Integer checker for the local three-prime boxes. The constants for the
ordinary integrals are explicit calculator inputs; the analytic derivation
of the row, column and cell capacities is not used by the checker. -/

set_option autoImplicit false
open scoped BigOperators

namespace GoldbachChowla.YWindow

structure PriceGrid where
  halfWidth : ℕ
  mesh : ℕ
  forwardLevel : ℕ := 500000
  rowMultipliers : Array ℕ := #[]
  colMultipliers : Array ℕ := #[]

def PriceGrid.den (g : PriceGrid) : ℕ := 1000000 * g.mesh
def PriceGrid.step (g : PriceGrid) : ℕ := 2 * g.halfWidth
def PriceGrid.x (g : PriceGrid) (i : ℕ) : ℕ :=
  (180000 - g.halfWidth) * g.mesh + g.step * i
def PriceGrid.y (g : PriceGrid) (j : ℕ) : ℕ :=
  (310000 - g.halfWidth) * g.mesh + g.step * j
def PriceGrid.level (g : PriceGrid) : ℕ := (g.forwardLevel - 2) * g.mesh
def PriceGrid.weightNum (g : PriceGrid) (i j : ℕ) : ℕ :=
  (g.x (i+1) + g.y (j+1)) * 10^9
def PriceGrid.rowNum (g : PriceGrid) (i : ℕ) : ℕ :=
  g.rowMultipliers.getD i 0 * g.den
def PriceGrid.colNum (g : PriceGrid) (j : ℕ) : ℕ :=
  g.colMultipliers.getD j 0 * g.den
def PriceGrid.tailNum (g : PriceGrid) (i j : ℕ) : ℕ :=
  g.weightNum i j - g.rowNum i - g.colNum j

/-- Capacities in units of (10^{-18} P_J/log N). Each capacity is rounded
up separately. The analytic integral endpoints used are (157266201/10^{13})
and (235713942/10^{11}) for the two ordinary coefficients. -/
def PriceGrid.stripCap (g : PriceGrid) (lo hi : ℕ) : ℕ :=
  roundUp (2 * 157266201 * g.den * g.step * 10^5) (lo * (g.level - hi))

def PriceGrid.rowCap (g : PriceGrid) (i : ℕ) : ℕ := g.stripCap (g.x i) (g.x (i+1))
def PriceGrid.colCap (g : PriceGrid) (j : ℕ) : ℕ := g.stripCap (g.y j) (g.y (j+1))

def PriceGrid.cellCap (g : PriceGrid) (i j : ℕ) : ℕ :=
  let s := g.x (i+1) + g.y (j+1)
  let xy := g.x i * g.y j
  min
    (roundUp (2 * 157266201 * g.den * g.step^2 * 10^5) (xy * (g.level - s)))
    (roundUp (235713942 * g.den * g.step^2 * 10^7) (xy * (g.den - s)))

def fastSum (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

theorem fastSum_eq (n : ℕ) (f : ℕ → ℕ) :
    fastSum n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold fastSum
  rw [← List.toFinset_range, List.sum_toFinset _ (List.nodup_range)]

def PriceGrid.cost (g : PriceGrid) : ℕ :=
  fastSum g.mesh (fun i => g.rowNum i * g.rowCap i) +
    fastSum g.mesh (fun j => g.colNum j * g.colCap j) +
    fastSum g.mesh (fun i => fastSum g.mesh (fun j => g.tailNum i j * g.cellCap i j))

private theorem tail_cast (s r c : ℕ) :
    max (0 : ℝ) ((s : ℝ) - r - c) = ((s - r - c : ℕ) : ℝ) := by
  by_cases h : r + c ≤ s
  · have hr : r ≤ s := by omega
    have hc : c ≤ s - r := by omega
    have h₁ : (0 : ℝ) ≤ (s : ℝ) - r - c := by
      have hh : (r : ℝ) + c ≤ (s : ℝ) := by exact_mod_cast h
      linarith
    rw [max_eq_right h₁, Nat.cast_sub hc, Nat.cast_sub hr]
  · have h₁ : (s : ℝ) - r - c ≤ 0 := by
      have hh : (s : ℝ) ≤ (r : ℝ) + c := by
        exact_mod_cast (show s ≤ r + c by omega)
      linarith
    rw [max_eq_left h₁, show s - r - c = 0 by omega, Nat.cast_zero]

/-- Mass inputs are scaled by (10^{18}); the weights are scaled by
`g.den * 10^9`. The same inequality can be applied to any grid proof's
mass matrix after those two scalings. -/
theorem PriceGrid.mass_sum_le_cost (g : PriceGrid)
    (mass : Fin g.mesh → Fin g.mesh → ℝ)
    (h₀ : ∀ i j, 0 ≤ mass i j)
    (hc : ∀ i j, mass i j ≤ g.cellCap i j)
    (hr : ∀ i, (∑ j, mass i j) ≤ g.rowCap i)
    (hs : ∀ j, (∑ i, mass i j) ≤ g.colCap j) :
    (∑ i : Fin g.mesh, ∑ j : Fin g.mesh, (g.weightNum i j : ℝ) * mass i j) ≤ g.cost := by
  have hd := joint_caps_upper mass
    (fun i j => (g.weightNum i j : ℝ)) (fun i j => (g.cellCap i j : ℝ))
    (fun i => (g.rowCap i : ℝ)) (fun i => (g.rowNum i : ℝ))
    (fun j => (g.colCap j : ℝ)) (fun j => (g.colNum j : ℝ))
    h₀ hc hr hs (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
  simp only [tail_cast] at hd
  unfold PriceGrid.cost PriceGrid.tailNum
  simpa only [fastSum_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_sum] using hd

theorem PriceGrid.normalized_sum_le (g : PriceGrid) (hmesh : 0 < g.mesh)
    (mass : Fin g.mesh → Fin g.mesh → ℝ)
    (h₀ : ∀ i j, 0 ≤ mass i j)
    (hc : ∀ i j, mass i j ≤ g.cellCap i j)
    (hr : ∀ i, (∑ j, mass i j) ≤ g.rowCap i)
    (hs : ∀ j, (∑ i, mass i j) ≤ g.colCap j)
    (bound : ℕ) (hcost : g.cost ≤ bound * g.den * 10^15) :
    (∑ i : Fin g.mesh, ∑ j : Fin g.mesh, (g.weightNum i j : ℝ) * mass i j) /
      ((g.den : ℝ) * 10^27) ≤ (bound : ℝ) / 10^12 := by
  have hdenNat : 0 < g.den := by unfold PriceGrid.den; positivity
  have hden : 0 < (g.den : ℝ) := by exact_mod_cast hdenNat
  apply (div_le_iff₀ (by positivity : 0 < (g.den : ℝ) * 10^27)).2
  refine (g.mass_sum_le_cost mass h₀ hc hr hs).trans ?_
  have h : (g.cost : ℝ) ≤ (bound : ℝ) * (g.den : ℝ) * 10^15 := by
    exact_mod_cast hcost
  convert h using 1; ring

end GoldbachChowla.YWindow
