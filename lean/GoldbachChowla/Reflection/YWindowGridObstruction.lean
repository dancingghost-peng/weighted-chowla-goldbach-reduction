import GoldbachChowla.Reflection.YWindowGrid

/-! A deliberately simple feasible witness for the *relaxed pricing model*
at half-width .0048. It is not a lower bound for arithmetic mass. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace GoldbachChowla.YWindow

def idealGrid : PriceGrid where
  halfWidth := 4800
  mesh := 32

/-- Inner capacities use the more favorable zero-slack formula and the
paper's lower endpoints (I_g ge 15653324/10^{12}),
(R_{sigma=0}ge 234247/10^8), rounded down. -/
def idealStrip (lo hi : ℕ) : ℕ :=
  (2 * 15653324 * idealGrid.den * idealGrid.step * 10^6) /
    (hi * (idealGrid.den / 2 - lo))

def idealRow (i : ℕ) : ℕ := idealStrip (idealGrid.x i) (idealGrid.x (i+1))
def idealCol (j : ℕ) : ℕ := idealStrip (idealGrid.y j) (idealGrid.y (j+1))

def idealCell (i j : ℕ) : ℕ :=
  let s := idealGrid.x i + idealGrid.y j
  let xy := idealGrid.x (i+1) * idealGrid.y (j+1)
  min
    ((2 * 15653324 * idealGrid.den * idealGrid.step^2 * 10^6) /
      (xy * (idealGrid.den / 2 - s)))
    ((234247 * idealGrid.den * idealGrid.step^2 * 10^10) /
      (xy * (idealGrid.den - s)))

def idealWitness (i j : ℕ) : ℕ :=
  min (idealCell i j) (min (idealRow i / idealGrid.mesh) (idealCol j / idealGrid.mesh))

theorem witness_feasible_cells (i j : Fin idealGrid.mesh) :
    idealWitness i j ≤ idealCell i j := min_le_left _ _

theorem witness_feasible_rows (i : Fin idealGrid.mesh) :
    (∑ j : Fin idealGrid.mesh, idealWitness i j) ≤ idealRow i := by
  calc
    _ ≤ ∑ _j : Fin idealGrid.mesh, idealRow i / idealGrid.mesh :=
      Finset.sum_le_sum (fun j _ => (min_le_right _ _).trans (min_le_left _ _))
    _ ≤ _ := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self (idealRow i) idealGrid.mesh

theorem witness_feasible_cols (j : Fin idealGrid.mesh) :
    (∑ i : Fin idealGrid.mesh, idealWitness i j) ≤ idealCol j := by
  calc
    _ ≤ ∑ _i : Fin idealGrid.mesh, idealCol j / idealGrid.mesh :=
      Finset.sum_le_sum (fun i _ => (min_le_right _ _).trans (min_le_right _ _))
    _ ≤ _ := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self (idealCol j) idealGrid.mesh

def idealWeight (i j : ℕ) : ℕ := (idealGrid.x i + idealGrid.y j) * 10^9

def idealWitnessValue : ℕ :=
  fastSum idealGrid.mesh (fun i =>
    fastSum idealGrid.mesh (fun j => idealWeight i j * idealWitness i j))

theorem ideal_witness_exceeds_budget :
    2220000 * idealGrid.den * 10^15 ≤ idealWitnessValue := by
  decide +kernel

/-- At least 2.22 units of (10^{-6}) is feasible in this finite relaxation,
using inner bounds for each of the four capacity families. -/
theorem exists_ideal_mass_above_budget :
    ∃ mass : Fin idealGrid.mesh → Fin idealGrid.mesh → ℕ,
      (∀ i j, mass i j ≤ idealCell i j) ∧
      (∀ i, (∑ j, mass i j) ≤ idealRow i) ∧
      (∀ j, (∑ i, mass i j) ≤ idealCol j) ∧
      2220000 * idealGrid.den * 10^15 ≤
        ∑ i : Fin idealGrid.mesh, ∑ j : Fin idealGrid.mesh, idealWeight i j * mass i j := by
  refine ⟨fun i j => idealWitness i j, witness_feasible_cells, witness_feasible_rows,
    witness_feasible_cols, ?_⟩
  simpa only [idealWitnessValue, fastSum_eq] using ideal_witness_exceeds_budget

end GoldbachChowla.YWindow
