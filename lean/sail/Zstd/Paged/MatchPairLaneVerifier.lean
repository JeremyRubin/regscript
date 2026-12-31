import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import Zstd.Paged.MatchPairCode

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem pairStart : ∀ (l : Lane) op w, runSegment code op 4 (ZstdPC.copy+l.pc) w =
    .tail (address (ZstdPC.copy+l.pc+4)) (l.args op w) := by
  intro l op w
  cases l <;> rw [Indexed.replay_eq] <;> rfl

theorem pairNext : ∀ (l : Lane) op w, runSegment code op l.steps (ZstdPC.copy+l.pc+6) w =
    .tail (address (ZstdPC.copy+189)) (l.after op w) := by
  intro l op w
  cases l <;> rw [Indexed.replay_eq] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
