import WalkExecBranchRun
import WalkExecPackedLinked
import PolicyDataBound
import VerifierPolicyVerify
import VerifierTruth
import VerifierSourceRegister
import VerifierSourceBank
import VerifierSourceSlot
import VerifierInvoke

/-! Bind replay to one release image. The branch and VERIFY handlers
  share the operand lookup used by MOVE. Packed policy execution
  rejoins the same policy call as the effect dispatcher. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

structure ReplayCode : Prop where
  control : ControlCode text rodata dataAddress routineScanSite walkStart batchId
    6361 3198 batchId.reader
  branch : BranchCode text rodata dataAddress walkStart batchId.reader
  verify : VerifyBlocks text rodata dataAddress 6361
  move : MoveCode text walkStart 3216 6361
  linked : PolicyOp.Move.Linked text rodata 6361 4423 4268 4027 4435
  access : SourceOp.AccessCode code 4268
  packed : PackedCode text walkStart 3216 6361 4964 6065 3453
  guard : Batch.Guard code batchId
  invoke : Batch.Invoke text batchId
  execute : Batch.Execute code batchId

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem verifier_replay : ReplayCode := by
  have access : SourceOp.AccessCode code 4268 := ⟨source_registers, source_banks, source_slots⟩
  exact {
    control := ⟨walk_headers, walk_scan.toLayout, exec_effect, policy_reserve_code,
      exec_driver, exec_finish, walk_repeat, walk_continuations⟩
    branch := ⟨rfl, source_data, 3285, 4268, exec_if, access⟩
    verify := ⟨rfl, source_data, 4423, 4268, ⟨policy_verify_code, operand_code, policy_verify_target⟩,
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
