import VerifierFetch
import Zstd.Paged.MatchPairCode

namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

open Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem pairStart : ∀ (l : Lane) op w, runSegment code op 4 (8788+l.pc) w =
    .tail (address (8788+l.pc+4)) (l.args op w) := by
  intro l; cases l <;> exact fun _ _ => rfl

theorem pairNext : ∀ (l : Lane) op w, runSegment code op l.steps (8788+l.pc+6) w =
    .tail (address (8788+189)) (l.after op w) := by
  intro l; cases l <;> exact fun _ _ => rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
