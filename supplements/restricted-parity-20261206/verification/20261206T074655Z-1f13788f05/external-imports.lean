import GoldbachChowla.Analytic.SourceEffectiveFactors
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
open Lean Elab Command
run_cmd do
  let env := ← getEnv
  for m in env.header.moduleNames do
    logInfo m!"EXTERNAL {m}"
