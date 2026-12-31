import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Huffman.StreamsMarkerCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Block.Streams

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_streams_marker_second : MarkerCode code (ZstdPC.block+467) (ZstdPC.block+748) 6 28 6 7 28 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
