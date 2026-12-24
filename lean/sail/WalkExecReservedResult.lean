import WalkExecMainFinish
import WalkExecReservedReplay

/-! Connect the release decision to the walk on every storage path. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner workspace slots width storage : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory} {work : Work} {calls : UInt32}
  {cost length pos : Nat} {ok : Bool}

theorem MainEntry.reserved {l : Site} {policy take n : Nat} {stream : List UInt8}
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (arena : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (v 10+80) = caller 11) (counters : StreamCounters v m length pos)
    (ops : ReservedList dir.main n) (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (dispatch : UnitDispatch ((services {host with program}).located dir))
    (effects : ReservedEffects ((services {host with program}).located dir))
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length) :
    ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
      FinishedPaths text domain s v caller pc a site workspace slots width dir
        (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length addr bytes.length)
        (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
          work.remaining.toNat).isSome := by
  obtain ⟨_, _, _, parsed, _⟩ := preflightDecision.complete decision
  rw [preflightDecision.reserved decision parsed ops remaining services host dispatch effects]
  apply run.finish input arena apart decision parsed base counters
  intro back a owner calls walk stream _ _
  obtain ⟨z, done, _⟩ := walk.reservedList headers layout code handler driver finish debitCode
    input.toDequeCaller space stream rfl (mainReader.unread parsed) ops
  exact ⟨z, done⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
