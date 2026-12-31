import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Huffman.StreamsJumpCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Block.Streams

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_streams_jump : ∀ second, JumpCode code ZstdPC.block second := by
  intro second
  cases second <;> constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_streams_end : EndCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
