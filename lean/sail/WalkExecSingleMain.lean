import WalkExecReservedPaths
import WalkExecSingleResult
import WalkExecTarget

/-! Complete the first literal call through the returned Boolean.
  All entry and invocation facts use the same directory lookup. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr workspace slots width cost start owner first len : Nat}
  {program bs rest stream wire : Bytes} {work : Work} {dir : ReleaseControl.Directory}
  {l : Site} {b id arity : UInt8} {calls : UInt32} {peak : RoutineDepth.Frames}
  {effects : ReleaseBatch.Effects ReleaseMachine.State} {values : List Bytes}
  {n j length pos policy take : Nat}

structure SingleEffects (e : ReleaseControl.Effects ReleaseMachine.State) : Prop where
  dispatch : UnitDispatch e
  main : ReservedEffects e
  body : ∀ i, ReservedEffects (e.callee i)
  restore : RestoreFields e
  literal : ∀ defs,
    LiteralEffects (ReleaseControl.callEffects e (ReleaseControl.invoke e defs) [] 0)

theorem MainEntry.reservedCall {writePC cell reader : Nat}
    (run : MainEntry text domain s v caller pc m site start program addr bytes workspace slots width work)
    (input : DequeInput domain v caller pc m program addr bytes work workspace)
    (arena : ArenaSpace domain v workspace slots width) (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length addr bytes.length)
    (sep : WriteSeparation domain v workspace width (caller 11) program.length addr bytes.length)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (base : readLE m 8 (v 10+80) = caller 11)
    (counters : StreamCounters v m length pos) (remaining : length = pos + stream.length)
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs =
      some (values.map Arg.literal, recordTail b rest))
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (selected : dir.routines[id.toNat]? = some wire)
    (ops : ReservedList wire n) (suffix : ReservedList rest j)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host)
    (model : SingleEffects ((services {host with program}).located dir))
    (rom : addr ≠ 0)
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (guard : Batch.Guard (loadLinked text 0) l) (execute : Batch.Execute (loadLinked text 0) l)
    (invoke : Batch.Invoke text l) (writer : WriteCode text l writePC cell)
    (arguments : Batch.ArgumentCode text l reader take) :
    ∃ a, ReturnedCall text domain s v caller pc a site workspace slots width program dir addr bytes
      (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
        work.remaining.toNat).isSome := by
  obtain ⟨defs, first, bodyWire, defn, ready, body, summary, compiled⟩ :=
    preflightDecision.target decision parsed inputs
  have eq : bodyWire = wire :=
    Option.some.inj ((List.getElem?_zip_eq_some.mp body).2.symm.trans selected)
  subst bodyWire
  let c := readLE m 4 (v 10+24)
  have initial : c = c.toUInt32.toNat := (UInt32.toNat_ofNat_of_lt' (read_fits m 4 _)).symm
  obtain ⟨a, writes, data, records, launch⟩ :=
    run.launch input arena apart decision parsed initial base
  have paths := launch.firstCall (stream := stream) input arena header apart sep rom writes data
    data.masksClear parsed (records defs ready) head kind funded inputs body summary read
    (model.literal defs) capacity headers layout driver guard execute invoke writer arguments
  rw [preflightDecision.singleOK decision parsed ready head kind funded inputs read summary
    compiled ops suffix remaining services host model.dispatch model.main (model.body _) model.restore
    (model.literal defs)]
  exact ⟨a, paths.finishReserved headers layout code handler driver finish debitCode
    input.toDequeCaller space parsed head funded body read ops suffix arena
    (counters.scanned input.toDequeCaller writes arena)⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
