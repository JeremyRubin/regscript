import WalkExecStoreMain
import WalkExecMoveLinked
import PolicyDataBound
import VerifierPolicyVerify
import VerifierExecEffect
import VerifierTruth
import VerifierSourceRegister
import VerifierSourceBank
import VerifierSourceSlot
import WalkExecControlBytes

/-! From deque entry to return for a scanned main with IF and REPEAT. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_metered {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos cost ticks : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (stack : PolicySpace domain (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos)
    (outer : readLE m 1 (dequeView caller 10+72) = 0)
    (ops : MeteredRange Tests.immediate [] 0 dir.main cost ticks)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir)) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        FinishedPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length
            dataAddress rodata.length)
          (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
            work.remaining.toNat).isSome) s :=
  (deque_main entry ram input space header).map fun _ run =>
    run.metered input space apart decision base counters outer ops remaining services host model
      ⟨walk_headers, walk_scan.toLayout, exec_effect, policy_reserve_code, exec_driver,
        exec_finish, walk_repeat, walk_continuations⟩
      ⟨rfl, source_data, _, _, exec_if, source_registers, source_banks, source_slots⟩ stack

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_sources {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (stack : MoveSpace domain (dequeView caller) (caller 11) program.length
      rodata.length workspace width)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos)
    (outer : readLE m 1 (dequeView caller 10+72) = 0)
    (inactive : readLE m 1 (dequeView caller 10+73) = 0)
    (gap : workspace+workspaceSize slots width ≤ dequeView caller 2-768 ∨
      dequeView caller 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (ops : MainRange dir)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir))
    (assign : AssignEffects ((services {host with program}).located dir)) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        ResultPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshSources domain v p dir (caller 11) program.length
            dataAddress rodata.length workspace slots width) m work
          (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
            work.remaining.toNat)) s := by
  have code : ControlCode text rodata dataAddress routineScanSite walkStart batchId
      6361 3198 batchId.reader :=
    ⟨walk_headers, walk_scan.toLayout, exec_effect, policy_reserve_code, exec_driver,
      exec_finish, walk_repeat, walk_continuations⟩
  have linked : BranchCode text rodata dataAddress walkStart batchId.reader :=
    ⟨rfl, source_data, _, _, exec_if, source_registers, source_banks, source_slots⟩
  have blocks : VerifyBlocks text rodata dataAddress 6361 :=
    ⟨rfl, source_data, 4423, 4268, ⟨policy_verify_code, operand_code, policy_verify_target⟩,
      source_code, source_registers, source_banks, source_slots⟩
  apply (deque_main entry ram input space header).map
  intro back run
  cases ops with
  | sources range =>
    exact run.sources input space header apart decision base counters outer inactive
      (by omega) endPtr range remaining services host model code linked blocks stack.toPolicySpace
  | assign head family dst lo hi range =>
    obtain ⟨fee, _, _, parsed, enough, _⟩ := preflightDecision.complete decision
    exact run.finishSources input space header apart decision parsed base counters outer inactive
      (SourceExecution.assign input.toDequeCaller space apart decision parsed enough gap endPtr
        head family dst lo hi range remaining model assign code linked blocks exec_move
        policy_move_linked stack)

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
