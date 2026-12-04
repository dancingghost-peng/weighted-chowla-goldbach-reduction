import GoldbachChowla.Certificate.GridThreeCoarse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridThree_base_slice_2560 :
    gridThreeBaseSlice 1364 1364 256 = 644674339 := by
  decide +kernel

theorem gridThree_slice_upper_2560 :
    gridThreeSlice 1364 1364 256 ≤ 644674339 := by
  have h := gridThreeSlice_le_base 1364 1364 256
  rw [gridThree_base_slice_2560] at h
  exact h

theorem gridThree_base_slice_2561 :
    gridThreeBaseSlice 1365 1365 256 = 322100938 := by
  decide +kernel

theorem gridThree_slice_upper_2561 :
    gridThreeSlice 1365 1365 256 ≤ 322100938 := by
  have h := gridThreeSlice_le_base 1365 1365 256
  rw [gridThree_base_slice_2561] at h
  exact h

end GoldbachChowla.Certificate
