import RegScript.RV.Verifier.Indexed
import Zstd.Huffman.StreamsPartCode
import Zstd.Huffman.StreamsMarkerFirstVerifier
import Zstd.Huffman.StreamsMarkerSecondVerifier
import Zstd.Huffman.StreamsMarkerThirdVerifier
import Zstd.Huffman.StreamsMarkerLastVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Block.Streams

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

theorem zstd_streams_part (p : Part) : PartCode code ZstdPC.block p := by
  cases p <;> constructor
  all_goals first
    | (intros; rw [Indexed.replay_eq]; rfl)
    | exact zstd_streams_marker_first | exact zstd_streams_marker_second
    | exact zstd_streams_marker_third | exact zstd_streams_marker_last

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
