import VerifierFetch
import Zstd.Huffman.StreamsMarkerCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Block.Streams

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_streams_marker_second : MarkerCode code (6833+467) (6833+748) 6 28 6 7 28 := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
