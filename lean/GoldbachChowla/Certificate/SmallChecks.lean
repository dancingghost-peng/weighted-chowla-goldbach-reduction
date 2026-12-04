import GoldbachChowla.Certificate.IntegerChecker

/-! Small kernel-computed checks against the independently implemented Python
enclosure. These do not certify the full grid enumeration or actual integrals. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace GoldbachChowla.Certificate

theorem check_three_first_cell : cellCharge 4096 [512,512] = 305374593 := by decide

theorem check_three_central_cell : cellCharge 4096 [1300,1300] = 324453634 := by decide

theorem check_four_first_cell : cellCharge 1024 [128,128,128] = 306613030 := by decide

theorem check_five_zero_cell : cellCharge 256 [32,32,32,32] = 0 := by decide

theorem check_invalid_order : cellCharge 128 [18,16] = 0 := by decide

end GoldbachChowla.Certificate
