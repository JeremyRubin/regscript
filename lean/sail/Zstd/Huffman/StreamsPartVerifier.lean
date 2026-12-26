import Zstd.Huffman.StreamsPartCode
import Zstd.Huffman.StreamsMarkerFirstVerifier
import Zstd.Huffman.StreamsMarkerSecondVerifier
import Zstd.Huffman.StreamsMarkerThirdVerifier
import Zstd.Huffman.StreamsMarkerLastVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Block.Streams

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

theorem zstd_streams_part (p : Part) : PartCode code 6833 p := by
  cases p with
  | first => exact ⟨fun _ _ => rfl,fun _ _ => rfl,zstd_streams_marker_first⟩
  | second => exact ⟨fun _ _ => rfl,fun _ _ => rfl,zstd_streams_marker_second⟩
  | third => exact ⟨fun _ _ => rfl,fun _ _ => rfl,zstd_streams_marker_third⟩
  | last => exact ⟨fun _ _ => rfl,fun _ _ => rfl,zstd_streams_marker_last⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
