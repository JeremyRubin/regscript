import ExecJoinCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind JOIN to the segment-list reader, both loops, the framed
length stores and their success and failure branches. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem join_calls : ExtensionOp.Join.Calls code 7326 2336 3638 3108 := by
  constructor <;> first
    | rw [Indexed.replay_eq]; intros; rfl
    | rw [Indexed.direct_eq]; rfl

theorem join_code : ExtensionOp.Join.Code code 7326 := by
  constructor <;> first
    | rw [Indexed.replay_eq]; intros; rfl
    | rw [Indexed.direct_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
