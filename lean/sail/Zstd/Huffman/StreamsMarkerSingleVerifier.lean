import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Huffman.StreamsMarkerCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Block.Streams

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_streams_marker_single : MarkerCode code (ZstdPC.block+278) (ZstdPC.block+391) 15 12 12 15 16 := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
