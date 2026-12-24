import WalkExecReservedCall

/-! Pass the original stream counters through both successful storage
  paths into the first literal call. Allocation failure still returns
  false before the first walk. -/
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

theorem FirstCallPaths.finishReserved
    (run : FirstCallPaths text domain s v caller pc m site start workspace slots width l program dir
      addr bytes work cost calls peak b id bs first wire.length (recordTail b rest) stream values effects)
    (headers : Headers text bytes addr start) (layout : Layout text start l)
    (code : EffectCode text bytes addr start policy)
    (handler : PolicyOp.ReserveCode text bytes addr policy take)
    (driver : DriverCode text site start l)
    (finish : ExecFinish text site start) (debitCode : Debit (loadLinked text 0) start)
    (entry : DequeCaller domain v caller pc)
    (space : PolicySpace domain v (caller 11) program.length addr bytes.length)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (head : dir.main = b::id::bs) (funded : cost < work.remaining.toNat)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (read : readArgs dir.cursorBanks.length arity.toNat bs =
      some (values.map Arg.literal, recordTail b rest))
    (ops : ReservedList wire n) (suffix : ReservedList rest j)
    (arena : ArenaSpace domain v workspace slots width)
    (counters : StreamCounters v (clearLengths m workspace) length pos) :
    ReturnedCall text domain s v caller pc m site workspace slots width program dir addr bytes
      (reservedCallOK dir.routines.length peak n j length pos
        (recordArgs effects dir.cursorBanks b (values.map Arg.literal)
          (dispatchState (mainState dir stream (work.remaining.toNat-cost))))) := by
  have small := (NanoBase.DirectorySpans.facts parsed).cursors
  apply AfterStorage.map run
  intro back a owner storage writes fills
  have kept : StreamCounters v a length pos := by
    apply counters.keep
    intro k lo hi
    apply writes
    intro fresh
    have := fresh.1.program.1.2
    omega
  apply Link.ThroughFills.map fills
  intro state result
  exact result.finishReserved headers layout code handler driver finish debitCode entry space
    parsed head funded body read ops suffix
    (kept.keep fun k lo hi => firstRAM.machine entry arena small (by omega) (by omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
