import Fractional.ConstantRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace GoldbachChowla.PublicSupplement.Fractional

theorem totalCharge_exact : totalCharge = 998957932722265 := by
  unfold totalCharge
  have hshape : (List.range 64).map rowCharge = [rowCharge 0, rowCharge 1, rowCharge 2, rowCharge 3, rowCharge 4, rowCharge 5, rowCharge 6, rowCharge 7, rowCharge 8, rowCharge 9, rowCharge 10, rowCharge 11, rowCharge 12, rowCharge 13, rowCharge 14, rowCharge 15, rowCharge 16, rowCharge 17, rowCharge 18, rowCharge 19, rowCharge 20, rowCharge 21, rowCharge 22, rowCharge 23, rowCharge 24, rowCharge 25, rowCharge 26, rowCharge 27, rowCharge 28, rowCharge 29, rowCharge 30, rowCharge 31, rowCharge 32, rowCharge 33, rowCharge 34, rowCharge 35, rowCharge 36, rowCharge 37, rowCharge 38, rowCharge 39, rowCharge 40, rowCharge 41, rowCharge 42, rowCharge 43, rowCharge 44, rowCharge 45, rowCharge 46, rowCharge 47, rowCharge 48, rowCharge 49, rowCharge 50, rowCharge 51, rowCharge 52, rowCharge 53, rowCharge 54, rowCharge 55, rowCharge 56, rowCharge 57, rowCharge 58, rowCharge 59, rowCharge 60, rowCharge 61, rowCharge 62, rowCharge 63] := by rfl
  rw [hshape]
  rw [rowCharge_00, rowCharge_01, rowCharge_02, rowCharge_03, rowCharge_04, rowCharge_05, rowCharge_06, rowCharge_07, rowCharge_08, rowCharge_09, rowCharge_10, rowCharge_11, rowCharge_12, rowCharge_13, rowCharge_14, rowCharge_15, rowCharge_16, rowCharge_17, rowCharge_18, rowCharge_19, rowCharge_20, rowCharge_21, rowCharge_22, rowCharge_23, rowCharge_24, rowCharge_25, rowCharge_26, rowCharge_27, rowCharge_28, rowCharge_29, rowCharge_30, rowCharge_31, rowCharge_32, rowCharge_33, rowCharge_34, rowCharge_35, rowCharge_36, rowCharge_37, rowCharge_38, rowCharge_39, rowCharge_40, rowCharge_41, rowCharge_42, rowCharge_43, rowCharge_44, rowCharge_45, rowCharge_46, rowCharge_47, rowCharge_48, rowCharge_49, rowCharge_50, rowCharge_51, rowCharge_52, rowCharge_53, rowCharge_54, rowCharge_55, rowCharge_56, rowCharge_57, rowCharge_58, rowCharge_59, rowCharge_60, rowCharge_61, rowCharge_62, rowCharge_63]
  decide +kernel

theorem totalCharge_ratio_exact : (totalCharge : ℚ) / roundingScale = certifiedUpper := by
  rw [totalCharge_exact]
  norm_num [roundingScale, certifiedUpper]

theorem totalCharge_ratio_lt : (totalCharge : ℚ) / roundingScale < (99896 : ℚ) / 10 ^ 6 := by
  rw [totalCharge_ratio_exact]
  exact certifiedUpper_lt

#print axioms totalCharge_exact
#print axioms totalCharge_ratio_exact
#print axioms totalCharge_ratio_lt

end GoldbachChowla.PublicSupplement.Fractional
