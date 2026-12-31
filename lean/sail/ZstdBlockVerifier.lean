import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdBlockCode

/-! Check the inlined literal decoder and zero-sequence transfer against
  the same linked image used for fetch and register execution. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_block_entry : Block.EntryCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_block_return : Block.ReturnCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_block_plain : Block.PlainCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

theorem zstd_block_sequence : Block.SequenceCode code ZstdPC.block ZstdPC.emit := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
