import WalkExecAllCallReady

/-! Unwind exactly one exhausted routine at the driver's stack check.
    A BATCH suspension runs one continuation ID read before handing
    control back to the record loader or the driver. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {m : RAM} {s : Cpu} {work : Work} {calls : UInt32}
  {cur f : Suspended} {fs : List Suspended} {frames : List Saved} {ids : List Nat} {l : Site}

structure CalleeReturn (e : Main) (s : Cpu) (m : RAM) (work : Work) (calls : UInt32)
    (f : Suspended) (fs : List Suspended) : Prop where
  state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
    e.addr e.bytes work calls f fs
  after : AfterPop e.text e.domain s e.v e.caller e.pc m e.site e.owner f.batch

theorem CalleeReturn.run (loop : AtLoop e.text e.domain s e.v e.caller e.pc m e.site e.owner)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls cur (f::fs))
    (done : cur.pos = cur.len) (depth : cur.depth = f.depth) :
    CalleeReturn e s (returnRAM e.v m fs.length (e.caller 11) f) work calls f fs := by
  obtain ⟨resumed, after⟩ := loop.pop code entry state.driver ⟨done, depth⟩
  exact ⟨state.driven entry .pop resumed, after⟩

theorem CalleeReturn.direct (back : CalleeReturn e s m work calls f fs)
    (plain : f.batch = false) : AtLoop e.text e.domain s e.v e.caller e.pc m e.site e.owner := by
  have step := back.after
  rw [plain] at step
  exact step

variable {lengths storage cursor slots p len : Nat} {callerRAM : RAM} {st : State}

theorem CalleeReturn.batchReady (back : CalleeReturn e s m work calls f fs)
    (ready : CallReady e lengths storage cursor callerRAM f frames ids st m)
    (code : DriverCode e.text e.site e.start l)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width) (batch : f.batch = true) :
    ∃ z, VisitWrites e.v z m ∧
      ExecutionState e.domain e.v z (e.caller 11) e.program e.dir.routines.length
        e.addr e.bytes work calls (f.afterId e.program) fs ∧
      CallReady e lengths storage cursor callerRAM (f.afterId e.program) frames ids st z ∧
      VisitOutcome e.text e.domain s e.v e.caller e.pc z e.site e.owner l e.dir.routines.length
        (Batch.onWire true e.dir.routines.length (f.rest e.program)) := by
  have step := back.after
  rw [batch] at step
  have call := step.continueBatch code.batch code.image
  have d := back.state.driver
  obtain ⟨z, writes, stack, pos, result⟩ := call.visit code entry d.stack d.current
    (d.data.source d.bounds)
  exact ⟨z, writes, back.state.driven entry writes.driver (d.afterId entry writes stack pos),
    ready.driver entry space arena (.driver writes.driver) rfl
      (fun i lo hi => writes i (by omega) (by omega)), result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
