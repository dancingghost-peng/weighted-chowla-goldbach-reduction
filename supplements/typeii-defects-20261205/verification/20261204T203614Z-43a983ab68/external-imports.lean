import GoldbachChowla.Analytic.ActualSourcePrefixBV
import GoldbachChowla.Analytic.CenterCoefficient
import GoldbachChowla.Analytic.CommonGcdPartition
import GoldbachChowla.Analytic.DivisorCubeHarmonic
import GoldbachChowla.Analytic.FiniteAbel
import GoldbachChowla.Analytic.GYUniform
import GoldbachChowla.Analytic.ReciprocalSquares
import GoldbachChowla.Analytic.SquareExpansion
import GoldbachChowla.Analytic.TotientSquareTail
import GoldbachChowla.Analytic.TotientSummatory
import GoldbachChowla.Assembly.WeightedReflectionReduction
import GoldbachChowla.Basic.Arithmetic
import GoldbachChowla.Source.NormalizationBridge
import GoldbachChowla.Source.SmallFactorCancellation
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
open Lean Elab Command
run_cmd do
  let env := ← getEnv
  for m in env.header.moduleNames do
    logInfo m!"TYPEII_EXTERNAL_MODULE {m}"
