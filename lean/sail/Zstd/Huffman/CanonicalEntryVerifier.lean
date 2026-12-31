import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Huffman.CanonicalCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Block.Canonical

theorem zstd_huffman_canonical_entry (op : Alu) (r : Registers) :
    runSegment code op 8 (ZstdPC.block+624) r =
    .read 4 (op.plus (lookup op r) 0) fun idx =>
      .tail (address (ZstdPC.block+632)) (entry op r idx) := by
  rw [Indexed.replay_eq]
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
