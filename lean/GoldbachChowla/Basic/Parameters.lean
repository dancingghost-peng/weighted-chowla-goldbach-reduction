import GoldbachChowla.Basic.Arithmetic
import GoldbachChowla.Basic.Shell
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace GoldbachChowla

/-- Numeric parameters are fixed before the target. No analytic estimates are fields. -/
structure FixedParameters where
  wheelPow : ℕ
  cutoffPow : ℕ
  wheel_gt_two : 2 < wheelPow

def cutoff (cutoffPow N : ℕ) : ℕ :=
  ⌈Real.sqrt N * (Real.log N) ^ cutoffPow⌉₊

/-- The actual convergent-product expression; its analytic properties are separate obligations. -/
def singularSeries (N : ℕ) : ℝ :=
  2 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p},
    (1 - 1 / (((p.val : ℝ) - 1) ^ 2))) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def mainScale (s : Shell) (N : ℕ) : ℝ := singularSeries N * shellLength s N

def wheelLimit (wheelPow N : ℕ) : ℝ := (Real.log N) ^ wheelPow

def wheelPrimes (wheelPow N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ⌊wheelLimit wheelPow N⌋₊).filter Nat.Prime

def wheelModulus (wheelPow N : ℕ) : ℕ := ∏ p ∈ wheelPrimes wheelPow N, p

def wheelMultiplier (wheelPow N : ℕ) : ℝ :=
  (wheelModulus wheelPow N : ℝ) / (Nat.totient (wheelModulus wheelPow N) : ℝ)

def wheelSource (s : Shell) (wheelPow N n : ℕ) : ℝ := by
  classical
  exact if shellMem s N n ∧ (N-n).Coprime (wheelModulus wheelPow N)
    then wheelMultiplier wheelPow N else 0

def wheelBudget (s : Shell) (wheelPow N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ico 1 N).filter Nat.Prime, wheelSource s wheelPow N p

def wheelLocalFactor (wheelPow N : ℕ) : ℝ :=
  wheelMultiplier wheelPow N *
    ∏ p ∈ (wheelPrimes wheelPow N).filter (fun p => ¬ p ∣ N),
      (1 - 1 / ((p : ℝ) - 1))

theorem wheelMultiplier_nonneg (wheelPow N : ℕ) : 0 ≤ wheelMultiplier wheelPow N := by
  unfold wheelMultiplier
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem wheelSource_nonneg (s : Shell) (wheelPow N n : ℕ) :
    0 ≤ wheelSource s wheelPow N n := by
  unfold wheelSource
  split
  · exact wheelMultiplier_nonneg wheelPow N
  · exact le_rfl

theorem wheelBudget_nonneg (s : Shell) (wheelPow N : ℕ) :
    0 ≤ wheelBudget s wheelPow N := by
  unfold wheelBudget
  exact Finset.sum_nonneg fun p _ => wheelSource_nonneg s wheelPow N p

theorem wheelSource_eq_zero_of_not_shell (s : Shell) (wheelPow N n : ℕ)
    (hn : ¬ shellMem s N n) : wheelSource s wheelPow N n = 0 := by
  simp [wheelSource, hn]

end GoldbachChowla
