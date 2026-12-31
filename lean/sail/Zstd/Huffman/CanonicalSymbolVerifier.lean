import RegScript.RV.Verifier.Indexed
import Zstd.Huffman.CanonicalEntryVerifier

namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_huffman_canonical_symbol : Block.Canonical.SymbolCode code ZstdPC.block := by
  refine ⟨?_,?_,zstd_huffman_canonical_entry,?_⟩ <;> intro op t <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
