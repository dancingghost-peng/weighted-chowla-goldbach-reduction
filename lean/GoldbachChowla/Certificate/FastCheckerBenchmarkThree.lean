import GoldbachChowla.Certificate.FastCheckerThree
import Mathlib.Util.CountHeartbeats

/-! Matching kernel-reduction benchmarks for the actual and proved-fast
three-coordinate checkers. Every displayed numerical value is rechecked. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option Elab.async false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace GoldbachChowla.Certificate

#count_heartbeats in
theorem benchmarkThree_original_first : cellCharge 4096 [512, 512] = 305374593 := by
  decide +kernel

#count_heartbeats in
theorem benchmarkThree_fast_first : fastCellChargeThree 4096 512 512 = 305374593 := by
  decide +kernel

#count_heartbeats in
theorem benchmarkThree_original_central : cellCharge 4096 [1300, 1300] = 324453634 := by
  decide +kernel

#count_heartbeats in
theorem benchmarkThree_fast_central : fastCellChargeThree 4096 1300 1300 = 324453634 := by
  decide +kernel

#count_heartbeats in
theorem benchmarkThree_original_eight :
    (((List.range 8).map (fun j => cellCharge 4096 [512, 512 + j])).sum) = 2429220663 := by
  decide +kernel

#count_heartbeats in
theorem benchmarkThree_fast_eight :
    (((List.range 8).map (fun j => fastCellChargeThree 4096 512 (512 + j))).sum) = 2429220663 := by
  decide +kernel

end GoldbachChowla.Certificate
