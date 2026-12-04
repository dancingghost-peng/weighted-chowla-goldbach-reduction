import GoldbachChowla.Certificate.SmallGridKernelBase

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem smallGrid7_chunk_000 : smallKernelChunkSum 7 128 8 0 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_001 : smallKernelChunkSum 7 128 8 1 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_002 : smallKernelChunkSum 7 128 8 2 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_003 : smallKernelChunkSum 7 128 8 3 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_004 : smallKernelChunkSum 7 128 8 4 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_005 : smallKernelChunkSum 7 128 8 5 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_006 : smallKernelChunkSum 7 128 8 6 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_007 : smallKernelChunkSum 7 128 8 7 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_008 : smallKernelChunkSum 7 128 8 8 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_009 : smallKernelChunkSum 7 128 8 9 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_010 : smallKernelChunkSum 7 128 8 10 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_011 : smallKernelChunkSum 7 128 8 11 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_012 : smallKernelChunkSum 7 128 8 12 = 143224562 := by
  decide +kernel

theorem smallGrid7_chunk_013 : smallKernelChunkSum 7 128 8 13 = 318552476 := by
  decide +kernel

theorem smallGrid7_chunk_014 : smallKernelChunkSum 7 128 8 14 = 0 := by
  decide +kernel

theorem smallGrid7_chunk_015 : smallKernelChunkSum 7 128 8 15 = 607839069 := by
  decide +kernel

end GoldbachChowla.Certificate
