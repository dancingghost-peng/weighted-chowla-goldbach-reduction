import GoldbachChowla.Certificate.ChunkedGridSlice

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace GoldbachChowla.Certificate

def fiveChunk1158Parents : List (List ℕ) := [
    [43, 49, 50, 51],
    [43, 49, 50, 52],
    [43, 49, 50, 53],
    [43, 49, 50, 54],
    [43, 49, 50, 55],
    [43, 49, 50, 56],
    [43, 49, 51, 51],
    [43, 49, 51, 52],
    [43, 49, 51, 53],
    [43, 49, 51, 54],
    [43, 49, 51, 55],
    [43, 49, 51, 56],
    [43, 49, 52, 52],
    [43, 49, 52, 53],
    [43, 49, 52, 54],
    [43, 49, 52, 55],
    [43, 49, 53, 53],
    [43, 49, 53, 54],
    [43, 49, 53, 55],
    [43, 49, 54, 54],
    [43, 50, 50, 50],
    [43, 50, 50, 51],
    [43, 50, 50, 52],
    [43, 50, 50, 53],
    [43, 50, 50, 54],
    [43, 50, 50, 55],
    [43, 50, 50, 56],
    [43, 50, 51, 51],
    [43, 50, 51, 52],
    [43, 50, 51, 53],
    [43, 50, 51, 54],
    [43, 50, 51, 55]
  ]

theorem five_chunk_1158_parents : fiveParentChunk 1158 = fiveChunk1158Parents := by
  rw [fiveParentChunk_eq_slice]
  decide +kernel

end GoldbachChowla.Certificate
