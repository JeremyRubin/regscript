import VerifierFetch
import Zstd.Huffman.StreamsJumpCode

namespace RegScript.RV64.SailProof

open Verifier ZstdOp.Block.Streams

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_streams_jump : ∀ second, JumpCode code 6833 second := by
  intro second
  cases second <;> exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem zstd_streams_end : EndCode code 6833 := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
