import WalkExecAllWriteState
import WalkExecBaseByte
import ExecDigitsWrite

/-! The base writer consumes a result span in the current frame. It can
  reject a queue push or complete a register or bank write. Both
  paths restore the two caller frames and test the base status. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers} {m : RAM}
  {lengths storage pos cursor : Nat} {b : UInt8} {work : Work} {calls : UInt32} {rest xs : Bytes}
  {base byte policy writer take reader : Nat} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem baseStatus {ok : Bool} (links : BaseReads e.text e.bytes e.addr e.start base byte)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+273) m ok) :
    AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner (stepStatus ok.toNat) := by
  obtain ⟨_, _, kept, status, done⟩ := answer
  rw [← status]
  exact caller.baseReturn links.toBaseCode kept done

theorem sighashStatus {ok : Bool} (links : BaseReads e.text e.bytes e.addr e.start base byte)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+423) m ok) :
    AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner (stepStatus ok.toNat) := by
  obtain ⟨_, u, kept, status, done⟩ := answer
  rw [← status]
  exact caller.statusJump links.exit (links.flagBack rv _) kept done

theorem WriteState.failBase
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (links : BaseReads e.text e.bytes e.addr e.start base byte)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+273) m false) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s none
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have status := baseStatus links caller answer
  have failed := status.failed control.finish.status control.finish.image (by decide) (by decide)
  exact Link.ThroughMemory.done ⟨m,
    failed.free control.finish.status control.finish.exit control.finish.image, ready.kept, by simp⟩

theorem WriteState.finishBase {offset : Nat}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (control : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (links : BaseReads e.text e.bytes e.addr e.start base byte)
    (write : StepWriter e lengths storage writer)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (args : BaseArgs e.v t e.start b) (fits : xs.length ≤ 520)
    (inside : offset + xs.length ≤ 1648)
    (call : BaseOp.Write e.text e.domain s t u (e.start+273) writer (base+737) m
      (BaseOp.base t+offset) xs) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s (writeValue st b xs)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have := args.sp
  have := call.sp
  have := call.stack.top
  have invoke : WriteCall e s u m writer (base+737) (b.toNat%16) (BaseOp.base t+offset) xs :=
    ⟨call.fits, call.link, call.arg.trans args.machine, call.dst.trans args.dst,
      call.ptr, call.len, call.value, call.hit⟩
  have source : WriterSource e u (BaseOp.base t+offset) xs := fun _ => .inl (by omega)
  apply WriteOutcome.finish (write ready invoke (by omega) source fits) control entry
  intro back r ok returned spills kept
  exact baseStatus links (caller.keep spills)
    (BaseOp.Write.finish links.entry.toLayout control.finish.image call returned
      (fun i lo hi => kept i lo (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
