import Fractional.SelbergFinite
import Fractional.SelbergInversion
import Fractional.SelbergOptimal
import Fractional.IndexedSieve
import Fractional.IntervalMod
import Fractional.IntervalResidueError
import Fractional.SelbergWeightBound
import Fractional.SelbergError
import Fractional.SieveLevelSchedule
import Fractional.SieveLevelRough
import Fractional.TauSixBound
import TypeIIDefects.ArithmeticKernel
import TypeIIDefects.FiniteDefects
import TypeIIDefects.WeightedProjection
import TypeIIDefects.ActualTypeII
import TypeIIDefects.ActualSupportRectangle
import TypeIIDefects.OneRootSieve
import TypeIIDefects.OneRootSchedule
import TypeIIDefects.OneRootHarmonic
import TypeIIDefects.OneRootDenominator
import TypeIIDefects.ActualSupportAsymptotic
import TypeIIDefects.FiniteDefectsAudit
import TypeIIDefects.ProductRelations
import TypeIIDefects.RoughCoefficient
import TypeIIDefects.HighProductKernel
import TypeIIDefects.LowProductAggregation
import TypeIIDefects.LowProductBV
import TypeIIDefects.LowProductCenter
import TypeIIDefects.LowProductReflection
import TypeIIDefects.LowProductPrimeCorrection
import TypeIIDefects.LowProductPayout
import TypeIIDefects.LowProductDyadic
import TypeIIDefects.ResidualTransfer
import TypeIIDefects.All
import Lean.Util.CollectAxioms
import Lean.Elab.Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let expected : List String := ["Fractional.SelbergFinite", "Fractional.SelbergInversion", "Fractional.SelbergOptimal", "Fractional.IndexedSieve", "Fractional.IntervalMod", "Fractional.IntervalResidueError", "Fractional.SelbergWeightBound", "Fractional.SelbergError", "Fractional.SieveLevelSchedule", "Fractional.SieveLevelRough", "Fractional.TauSixBound", "TypeIIDefects.ArithmeticKernel", "TypeIIDefects.FiniteDefects", "TypeIIDefects.WeightedProjection", "TypeIIDefects.ActualTypeII", "TypeIIDefects.ActualSupportRectangle", "TypeIIDefects.OneRootSieve", "TypeIIDefects.OneRootSchedule", "TypeIIDefects.OneRootHarmonic", "TypeIIDefects.OneRootDenominator", "TypeIIDefects.ActualSupportAsymptotic", "TypeIIDefects.FiniteDefectsAudit", "TypeIIDefects.ProductRelations", "TypeIIDefects.RoughCoefficient", "TypeIIDefects.HighProductKernel", "TypeIIDefects.LowProductAggregation", "TypeIIDefects.LowProductBV", "TypeIIDefects.LowProductCenter", "TypeIIDefects.LowProductReflection", "TypeIIDefects.LowProductPrimeCorrection", "TypeIIDefects.LowProductPayout", "TypeIIDefects.LowProductDyadic", "TypeIIDefects.ResidualTransfer", "TypeIIDefects.All"]
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "Supplementary module missing from environment: {m}"
    logInfo m!"TYPEII_ENV_MODULE {m}"
  for m in env.header.moduleNames do
    logInfo m!"TYPEII_ENV_IMPORT {m}"
  let roots ← env.constants.foldM (init := (#[] : Array (Name × ConstantInfo))) fun roots name info => do
    let some idx := env.getModuleIdxFor? name | return roots
    let modName := env.header.moduleNames[idx]!
    unless (`TypeIIDefects).isPrefixOf modName do return roots
    return roots.push (name, info)
  if roots.isEmpty then throwError "No supplementary declarations audited"
  let mut union : NameSet := {}
  let mut logicalEdges : Nat := 0
  for (name, info) in roots do
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe/partial supplementary declaration: {name}"
    let used := info.type.getUsedConstants ++
      (info.value? (allowOpaque := true)).toArray.flatMap Expr.getUsedConstants
    for dep in used do
      let some depInfo := env.find? dep | throwError "Missing kernel dependency {dep} of {name}"
      if depInfo.isUnsafe || depInfo.isPartial then
        throwError "Unsafe/partial direct kernel dependency: {name} -> {dep}"
    logicalEdges := logicalEdges + used.size
    let axs ← collectAxioms name
    let bad := axs.filter (fun a => !([`Classical.choice, `Quot.sound, `propext].contains a))
    unless bad.isEmpty do throwError "Disallowed axioms for {name}: {bad}"
    for ax in axs do union := union.insert ax
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner: {name}"
    let modName := env.header.moduleNames[idx]!
    logInfo m!"TYPEII_ENV_DECL {modName} {name} private={isPrivateName name}"
    logInfo m!"TYPEII_ENV_SAFETY {name} unsafe={info.isUnsafe} partial={info.isPartial}"
    logInfo m!"TYPEII_ENV_TYPE_BEGIN {name}"
    logInfo m!"{info.type}"
    logInfo m!"TYPEII_ENV_TYPE_END {name}"
    logInfo m!"TYPEII_ENV_AXIOMS {name} {axs.toList}"
    match info with
    | .thmInfo _ => logInfo m!"TYPEII_ENV_THEOREM {modName} {name}"
    | _ => pure ()
  logInfo m!"TYPEII_ENV_AXIOM_UNION {union.toList}"
  logInfo m!"TYPEII_ENV_LOGICAL_EDGE_COUNT {logicalEdges}"
  logInfo m!"TYPEII_ENV_COUNT {roots.size}"
