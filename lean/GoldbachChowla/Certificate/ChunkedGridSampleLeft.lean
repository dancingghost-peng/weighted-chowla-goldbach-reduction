import GoldbachChowla.Certificate.ChunkedGridSampleParents

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem five_chunk_1158_left :
    (((fiveChunk1158Parents.take 16).map (kernelRefinedCharge 256)).sum) = 259048610 := by
  decide +kernel

end GoldbachChowla.Certificate
