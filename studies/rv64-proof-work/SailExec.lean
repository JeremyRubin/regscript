import SailTruth
import InputFinish
import InputPrefixCall
import InputPrefixRejectCode
import InputWitnessCode
import InputLoopCode
import InputAuthLeafCode
import InputSetupCode
import InputDebit
import PolicyDataCode
import ZstdEntry
import ExecPolicyVerifyCode
import WalkExecReservedResult
import WalkExecSingleMain
import WalkExecControlBytes

/-! Recheck policy execution and its table against each linked image. -/
namespace RegScript.RV64.SailProof

open CSource Replay WalkBatch.Preflight

noncomputable section

def inputStart : Nat :=
  ((Replay.proposed.find? fun t => t.pc == 19).map Transfer.dest).getD 0

def workspaceStart : Nat :=
  ((Replay.proposed.find? fun t => t.pc == inputStart+287).map Transfer.dest).getD 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_calls :
    Replay.callTarget code 19 = some (address inputStart) ∧
    Replay.callTarget code (inputStart+280) = some (address (routineScanSite-365)) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_prefix : Input.PrefixCode code inputStart := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_pooled_prefix : Input.PooledPrefixCode code inputStart := by
  constructor <;> first | (intro op w; rfl) | exact input_calls.1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_prefix_reject : Input.PrefixRejectCode code inputStart := by
  intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_count : Input.CountCode code inputStart := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_loop : Input.LoopCode code inputStart := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_select : Input.SelectCode code inputStart := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_auth_leaf : Input.AuthLeafCode code inputStart := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_auth : Input.AuthCode code inputStart := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_setup : Input.SetupCode code inputStart := by
  constructor <;> first | (intro op w; rfl) | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_debit : Input.DebitCode code inputStart (routineScanSite-365) workspaceStart := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, input_calls.2,
    fun _ _ => rfl, by decide +kernel, fun _ _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem zstd_entry : ZstdOp.EntryCode code 8532 8570 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by decide +kernel,
    fun _ _ => rfl, by decide +kernel, fun _ _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_finish : Input.FinishCode code inputStart workspaceStart := by
  constructor
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl, by decide +kernel⟩
  · constructor <;> intro op w <;> rfl
  · constructor
    · constructor <;> intro op w <;> rfl
    · intro op w; rfl
    · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_verify_code : PolicyOp.VerifyCode code 6361 4423 := by
  constructor <;> intros <;> first | rfl | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_verify_target {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain 0x1b078 rodata m) :
    PolicyOp.Target domain m 6361 19 139 := by
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem operand_code : SourceOp.OperandCode code 4423 4268 := by
  constructor <;> intros <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_layout : PolicyOp.Layout code 6361 := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_exec_entry : PolicyOp.Entry code 6361 := by
  refine ⟨policy_layout, ?_, ?_⟩ <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_move_code : PolicyOp.Move.Code code 6361 4423 4027 := by
  constructor <;> intros <;> first | rfl | decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_move_handler :
    PolicyOp.Move.Handler text rodata dataAddress 6361 4423 4268 4027 := by
  refine ⟨policy_exec_entry, policy_move_code, operand_code, ?_⟩
  intro domain m rom
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_reserved : PolicyOp.Reserved code 6361 (callee 75) := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_reserve_code : PolicyOp.ReserveCode text rodata dataAddress 6361 (callee 75) := by
  refine ⟨policy_exec_entry, policy_reserved, batch_take, ?_⟩
  intro domain m rom i selected
  rcases selected with h | h
  · have eq : i = ⟨30, by decide⟩ := Fin.ext h
    subst i
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  have eq : i = ⟨31, by decide⟩ := Fin.ext h
  subst i
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_effect : EffectCode text rodata dataAddress walkStart 6361 := by
  refine ⟨walk_effect.code, walk_effect.table, walk_scan_exit, ?_, by decide +kernel, ?_⟩
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_reserved {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos n : Nat} {program stream : List UInt8}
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
    (ops : ReservedList dir.main n) (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (dispatch : UnitDispatch ((services {host with program}).located dir))
    (effects : ReservedEffects ((services {host with program}).located dir)) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        FinishedPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length
            dataAddress rodata.length)
          (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
            work.remaining.toNat).isSome) s :=
  (deque_main entry ram input space header).map fun _ run =>
    run.reserved input space apart decision base counters ops remaining services host dispatch effects
      walk_headers walk_scan.toLayout exec_effect policy_reserve_code exec_driver exec_finish
      walk_debit stack

open ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_reserved_call {domain : Nat → Prop} {caller : Registers} {s : Cpu} {m : RAM}
    {workspace pc slots width length pos cost n j : Nat}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    {program bs wire rest stream : Bytes} {b id arity : UInt8} {values : List Bytes}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program
      dataAddress rodata work workspace)
    (arena : ArenaSpace domain (dequeView caller) workspace slots width) (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (sep : WriteSeparation domain (dequeView caller) workspace width (caller 11) program.length
      dataAddress rodata.length)
    (space : PolicySpace domain (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos) (remaining : length = pos + stream.length)
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs =
      some (values.map Arg.literal, recordTail b rest))
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (selected : dir.routines[id.toNat]? = some wire)
    (ops : ReservedList wire n) (suffix : ReservedList rest j)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : SingleEffects ((services {host with program}).located dir)) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, ReturnedCall text domain back (dequeView caller) caller pc a routineScanSite
        workspace slots width program dir dataAddress rodata
        (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
          work.remaining.toNat).isSome) s :=
  (deque_main entry ram input arena header).map fun _ run =>
    run.reservedCall input arena header apart sep space decision parsed base counters remaining
      head kind funded inputs read capacity selected ops suffix services host model (by decide)
      walk_headers walk_scan.toLayout exec_effect policy_reserve_code exec_driver exec_finish
      walk_debit push.toGuard batch_execute batch_invoke batch_writers batch_arguments

end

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
    (stack : PolicySpace domain (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos)
    (outer : readLE m 1 (dequeView caller 10+72) = 0)
    (inactive : readLE m 1 (dequeView caller 10+73) = 0)
    (gap : workspace+workspaceSize slots width ≤ dequeView caller 2-704 ∨
      dequeView caller 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (ops : SourceRange (initialTest dir) [] 0 dir.main)
    (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : MeteredEffects ((services {host with program}).located dir)) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        ResultPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshSources domain v p dir (caller 11) program.length
            dataAddress rodata.length workspace slots width) m work
          (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
            work.remaining.toNat)) s :=
  (deque_main entry ram input space header).map fun _ run =>
    run.sources input space header apart decision base counters outer inactive gap endPtr ops
      remaining services host model
      ⟨walk_headers, walk_scan.toLayout, exec_effect, policy_reserve_code, exec_driver,
        exec_finish, walk_repeat, walk_continuations⟩
      ⟨rfl, source_data, _, _, exec_if, source_registers, source_banks, source_slots⟩
      ⟨rfl, source_data, 4423, 4268, ⟨policy_verify_code, operand_code, policy_verify_target⟩,
        source_code, source_registers, source_banks, source_slots⟩ stack

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
