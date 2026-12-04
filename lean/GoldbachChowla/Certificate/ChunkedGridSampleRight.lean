import GoldbachChowla.Certificate.ChunkedGridSampleParents

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

theorem five_chunk_1158_right :
    (((fiveChunk1158Parents.drop 16).map (kernelRefinedCharge 256)).sum) = 162528609 := by
  decide +kernel

end GoldbachChowla.Certificate
