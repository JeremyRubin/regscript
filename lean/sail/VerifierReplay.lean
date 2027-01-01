import WalkExecBranchRun
import WalkExecPackedLinked
import WalkExecVerifyCall
import VerifierExecEffect
import PolicyDataBound
import VerifierPolicyVerify
import VerifierTruth
import VerifierSourceRegister
import VerifierSourceBank
import VerifierSourceSlot
import VerifierInvoke

/-! Bind replay to one release image. The branch and VERIFY handlers
  share the operand lookup used by MOVE. The packed and effect dispatchers
  call the same policy routine from different sites. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

structure ReplayCode : Prop where
  control : ControlCode text rodata dataAddress routineScanSite walkStart batchId
    5342 2327 batchId.reader
  branch : BranchCode text rodata dataAddress walkStart batchId.reader
  verify : VerifyBlocks text rodata dataAddress 5342
  move : MoveCode text walkStart 2345 5342
  linked : PolicyOp.Move.Linked text rodata 5342 3561 3392 3117 3129
  access : SourceOp.AccessCode code 3392
  packed : PackedCode text walkStart 2345 5342 3950 4982 2548
  guard : Batch.Guard code batchId
  invoke : Batch.Invoke text batchId
  execute : Batch.Execute code batchId

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem verifier_replay : ReplayCode := by
  have access : SourceOp.AccessCode code 3392 := ⟨source_registers, source_banks, source_slots⟩
  exact {
    control := ⟨walk_headers, walk_scan.toLayout, exec_effect, policy_exec_entry, take_leaf,
      exec_driver, exec_finish, walk_repeat, walk_continuations⟩
    branch := ⟨rfl, source_data, 2414, 3392, exec_if, access⟩
    verify := ⟨rfl, source_data, 3561, 3392, ⟨policy_verify_code, operand_code, policy_verify_target⟩,
      source_code, access⟩
    move := exec_move
    linked := policy_move_linked
    access := access
    packed := exec_packed
    guard := batch_push.toGuard
    invoke := batch_invoke
    execute := batch_execute }

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
