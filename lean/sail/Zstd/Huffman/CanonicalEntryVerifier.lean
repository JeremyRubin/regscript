import VerifierFetch
import Zstd.Huffman.CanonicalCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Block.Canonical

theorem zstd_huffman_canonical_entry (op : Alu) (r : Registers) :
    runSegment code op 8 (6833+624) r =
    .read 4 (op.plus (lookup op r) 0) fun idx =>
      .tail (address (6833+632)) (entry op r idx) := by rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
