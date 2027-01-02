import ExecJoinCode
import VerifierExecPolicy
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind JOIN to the segment-list reader, both loops, the framed
length stores and their success and failure branches. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem join_calls : ExtensionOp.Join.Calls code 7409 2345 3647 3117 := by
  constructor <;> first
    | rw [Indexed.replay_eq]; intros; rfl
    | rw [Indexed.direct_eq]; rfl

theorem join_copy : ExtensionOp.Join.CopyCode code 7409 5342 := by
  exact ⟨policy_join_call, by intro w; rw [Indexed.replay_eq]; rfl⟩

theorem join_code : ExtensionOp.Join.Code code 7409 := by
  constructor <;> first
    | rw [Indexed.replay_eq]; intros; rfl
    | rw [Indexed.direct_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
