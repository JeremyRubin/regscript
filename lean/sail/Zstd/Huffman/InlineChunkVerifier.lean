import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Huffman.InlineCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Emit.Inline

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_inline_chunk : ChunkCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_inline_debit : DebitCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
