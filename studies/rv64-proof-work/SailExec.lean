import SailCall
import WalkExecReservedResult
import ExecPolicyRun

/-! Recheck policy execution and its table against each linked image. -/
namespace RegScript.RV64.SailProof

open CSource Replay WalkBatch.Preflight

noncomputable section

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

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
