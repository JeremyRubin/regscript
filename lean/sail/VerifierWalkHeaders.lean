import VerifierWalkEntry
import WalkCommon

/-! Bind dispatch and the execution debit, including an exhausted budget. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_debit : WalkBatch.Debit code walkStart := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · intro op w; rw [Indexed.replay_eq]; rfl

  · intro op w; rw [Indexed.replay_eq]; rfl

theorem walk_headers : WalkBatch.Headers text rodata dataAddress walkStart :=
  ⟨verifier_image, walk_entry, walk_debit, walk_dispatch, walk_pop, walk_jump⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
