import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Sequence.WideCode

/-! Bind the eight-byte path of look to the linked compressed_block. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_sequence_wide : Block.WideCode code ZstdPC.block := by
  constructor <;> intros <;> rw [Indexed.replay_eq] <;> rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
