import GoldbachChowla.Certificate.GridFiveBatch000

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem gridFive_node2_32_32 : gridKernelSum 256 2 [32, 32] = 19455095018 := by
  rw [gridKernelSum_step 256 1 [32, 32] (by decide +kernel)]
  have hrange : gridBranchRange 256 1 [32, 32] = [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by
    decide +kernel
  rw [hrange]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.cons_append, List.nil_append,
      gridFive_leaf_0000,
      gridFive_leaf_0001,
      gridFive_leaf_0002,
      gridFive_leaf_0003,
      gridFive_leaf_0004,
      gridFive_leaf_0005,
      gridFive_leaf_0006,
      gridFive_leaf_0007,
      gridFive_leaf_0008,
      gridFive_leaf_0009,
      gridFive_leaf_0010,
      gridFive_leaf_0011,
      gridFive_leaf_0012,
      gridFive_leaf_0013,
      gridFive_leaf_0014,
      gridFive_leaf_0015,
      gridFive_leaf_0016,
      gridFive_leaf_0017,
      gridFive_leaf_0018,
      gridFive_leaf_0019,
      gridFive_leaf_0020,
      gridFive_leaf_0021,
      gridFive_leaf_0022,
      gridFive_leaf_0023,
      gridFive_leaf_0024,
      gridFive_leaf_0025,
      gridFive_leaf_0026,
      gridFive_leaf_0027,
      gridFive_leaf_0028,
      gridFive_leaf_0029,
      gridFive_leaf_0030,
      gridFive_leaf_0031]
  all_goals decide +kernel

end GoldbachChowla.Certificate
