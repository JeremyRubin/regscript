import RegScript.RV.Verifier.Indexed
import ExecDigitsRead
import VerifierLeaf

/-! Bind the two DIGITS byte reads and selector call to the linked release. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem digits_read_code : BaseOp.DigitsRead code 4483 2548 3595 := by
  constructor
  all_goals first
    | (exact ⟨fun op w => by rw [Indexed.replay_eq]; rfl, by rw [Indexed.direct_eq]; rfl⟩)
    | (intro op w; rw [Indexed.replay_eq]; rfl)
    | (intro w; rw [Indexed.replay_eq]; rfl)
    | (rw [Indexed.direct_eq]; rfl)
    | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
