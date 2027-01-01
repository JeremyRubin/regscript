import WalkAluCode
import RegScript.RV.Verifier.Indexed

/-! Bind the table lookup, hole checks and ordinal remapping to the verifier. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem alu_exec_code : WalkBatch.Grouped.ExecCode code 6468 := by
  constructor
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl
  · intro w; rw [Indexed.replay_eq]; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
