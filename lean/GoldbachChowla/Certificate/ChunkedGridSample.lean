import GoldbachChowla.Certificate.ChunkedGridSampleLeft
import GoldbachChowla.Certificate.ChunkedGridSampleRight

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

/-- A late, dense chunk: 32 actual parents beginning at index 37056.
This assertion certifies one chunk, not the complete mesh row. -/
theorem five_chunk_1158 : fiveChunkSum 1158 = 421577219 := by
  rw [fiveChunkSum, five_chunk_1158_parents]
  calc
    _ = (((fiveChunk1158Parents.take 16 ++ fiveChunk1158Parents.drop 16).map
        (kernelRefinedCharge 256)).sum) := by rw [List.take_append_drop]
    _ = ((fiveChunk1158Parents.take 16).map (kernelRefinedCharge 256)).sum +
        ((fiveChunk1158Parents.drop 16).map (kernelRefinedCharge 256)).sum := by
      rw [List.map_append, List.sum_append]
    _ = 421577219 := by rw [five_chunk_1158_left, five_chunk_1158_right]

end GoldbachChowla.Certificate
