import ExecHashWrite
import WalkExecAllSliceEntry
import WalkExecAllWriteState

/-! The hash writer can return through either a register or a deque
  push. Its spill area lies below the borrowed hash output, and the
  writer preserves the hash and walker return slots on both paths. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v u : Registers} {m : RAM}
  {lengths storage pos cursor pc p : Nat} {b : UInt8} {work : Work} {calls : UInt32}
  {rest xs : Bytes} {start writer policy take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteState.finishHash
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (write : StepWriter e lengths storage writer)
    (caller : SliceCaller e v pc b m)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (store : HashOp.WriteCode (loadLinked e.text 0) start writer)
    (call : HashOp.Write e.text e.domain s v u pc writer (start+188) m p xs)
    (source : WriterSource e u p xs) (fits : xs.length ≤ 520) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s (writeValue st b xs)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have := caller.sp
  have := call.sp
  have := call.stack.top
  have invoke : WriteCall e s u m writer (start+188) (b.toNat%16) p xs :=
    ⟨call.fits, call.link, call.machine.trans caller.machine, call.dst.trans caller.dst,
      call.ptr, call.len, call.value, call.hit⟩
  apply WriteOutcome.finish (write ready invoke (by omega) source fits) control entry
  intro back r ok returned spills kept
  exact caller.status spills (store.finish layout control.finish.image call returned
    (fun i lo hi => kept i lo (by omega)))

theorem WriteState.finishHashStack {offset : Nat}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (write : StepWriter e lengths storage writer)
    (caller : SliceCaller e v pc b m)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (store : HashOp.WriteCode (loadLinked e.text 0) start writer)
    (call : HashOp.Write e.text e.domain s v u pc writer (start+188) m
      (HashOp.base v+offset) xs)
    (inside : offset+xs.length ≤ 1224) (fits : xs.length ≤ 520) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s (writeValue st b xs)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have := caller.sp
  have := call.sp
  have := call.stack.top
  exact ready.finishHash control entry write caller layout store call
    (fun _ => .inl (by omega)) fits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
