import GoldbachChowla.Assembly.WeightedReflectionReduction
import GoldbachChowla.Basic.Arithmetic
import GoldbachChowla.Source.NormalizationBridge
import GoldbachChowla.Source.SmallFactorCancellation
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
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
