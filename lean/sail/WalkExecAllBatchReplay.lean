import WalkExecAllBatchReturn
import WalkExecAllBatchActivate

/-! Run all remaining BATCH calls and consume the final terminator before resuming the caller. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {lengths storage slots fee base limit pos : Nat}
  {callerRAM : RAM} {fs : List Suspended} {frames : List Saved}
  {ids : List Nat} {bs rest : Bytes} {st : State} {s : Cpu} {l : Site} {svc : Link.Services}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {more : List Call} {k : Scope}
  {reader take writePC cell cursorPC helper : Nat}

/-- Sibling invocations reuse the caller's residual fuel. Each one
    nevertheless pays for its own dispatch, loads and callee effects. -/
theorem BatchPending.run
    (pending : BatchPending e lengths storage callerRAM fs frames ids base limit bs st s)
    (records : Records e.dir bs more rest)
    (body : RoutineBody svc e lengths storage effects defs fs)
    (depths : ∀ g ∈ fs, g.depth ≤ frames.length)
    (driver : DriverCode e.text e.site e.start l)
    (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (advance : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (invoke : Batch.Invoke e.text l)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (compiled : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (meter : UnitDispatch effects)
    (model : BankArgEffects (callEffects effects
      (invokeFuel effects defs (e.dir.routines.length-fs.length)) ids (ifs frames)))
    (width : e.width = 520) (clear : fs = [] → readLE callerRAM 2 (e.v 2+10056) = 0) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (visit (callEffects effects (invokeFuel effects defs (e.dir.routines.length-fs.length))
        ids (ifs frames)) e.dir.cursorBanks more st)
      (BatchPending e lengths storage callerRAM fs frames ids base limit (255::rest)) := by
  apply records.replay driver execute entry space arena decision parsed compiled meter _ pending
  intro id arity args next cursor cur u t m work calls _ inputs start stop read paid
  have result := paid.step entry space constants arena writer ops advance linked peek read
    model (inputLimit parsed inputs) width driver invoke parsed body depths
  exact result.map fun ended =>
    ended.batchPending driver entry space arena rfl start stop
      (argumentSuffix paid.state rfl read true) clear

theorem BatchPending.replay
    (pending : BatchPending e lengths storage callerRAM e.activation.stack (k.saved e.activation) k.ids
      (e.activation.origin e.dir)
      (pos+rest.length) bs st s)
    (records : Records e.dir bs more rest)
    (body : RoutineBody svc e lengths storage effects defs e.activation.stack)
    (driver : DriverCode e.text e.site e.start l)
    (execute : Batch.Execute (loadLinked e.text 0) l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width (e.caller 11) e.program.length)
    (constants : ArgSpace e.domain e.v e.workspace e.width e.addr e.bytes.length)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (writer : WriteCode e.text l writePC cell) (ops : Batch.ArgumentCode e.text l reader take)
    (advance : Batch.Cursor (loadLinked e.text 0) l cursorPC)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) cursorPC)
    (peek : Batch.Peek.Code (loadLinked e.text 0) l helper)
    (invoke : Batch.Invoke e.text l)
    (decision : preflightDecision e.program e.budget = .inr e.dir)
    (parsed : ReleaseDirectory.parse e.program = some (e.dir,fee))
    (compiled : definitionsUsing Extensions.reader e.dir = some (.ready defs))
    (meter : UnitDispatch effects)
    (model : BankArgEffects (callEffects effects
      (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs))
    (width : e.width = 520) (caller : Protected e callerRAM)
    (root : k.aligned e.activation) (backed : k.backed e) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (visit (callEffects effects
        (invokeFuel effects defs (e.dir.routines.length-e.activation.stack.length)) k.ids k.ifs)
        e.dir.cursorBanks more st)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  rw [← (Scope.depths root).1] at model ⊢
  have result := pending.run records body (Scope.deep root) driver execute entry space
    constants arena writer
    ops advance linked peek invoke decision parsed compiled meter model width caller.empty
  exact result.map fun final => final.resume driver entry space arena caller root backed

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
