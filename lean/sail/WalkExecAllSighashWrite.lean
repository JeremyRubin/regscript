import WalkExecAllRead
import WalkExecAllSighashModel
import ExecSighashService

/-! A hit and a successful miss borrow the same physical slot. A failed
  host may modify that slot, but it cannot change any caller bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BaseOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

open CSource.Sighash BaseOp.Sighash

variable {svc : Link.Services} {effects : ReleaseControl.Effects State}
  {defs : List Routine} {flag : UInt8} {row : Fin 7} {d : Digest}

theorem BaseHandler.sighashWrite
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : CacheCode (loadLinked e.text 0) sites.base)
    (store : DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer)
    (abi : BaseArgs e.v t e.start b 423)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (live : BaseOp.Sighash.Live e.domain t u (e.start+423) m row)
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+493) u m)
    (out : SourceOp.Borrow e.domain m (SighashCache.slot t row) d.val) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (writeValue st b d.val) (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have machine := handler.machine abi ready.state.budget
  obtain ⟨r, call⟩ := code.write (d := d) store handler.move.image hit live machine.room out
  have := abi.sp
  have := call.sp
  have := call.stack.top
  have invoke : WriteCall e s r m writer (sites.base+737) (b.toNat%16)
      (SighashCache.slot t row) d.val :=
    ⟨call.fits, call.link, call.arg.trans abi.machine, call.dst.trans abi.dst,
      call.ptr, call.len, call.value, call.hit⟩
  have source : WriterSource e r (SighashCache.slot t row) d.val := by
    rw [show SighashCache.slot t row = SighashCache.slot e.v row by
      unfold SighashCache.slot; rw [abi.machine]]
    exact .sighash row d
  apply Run.services
  apply WriteOutcome.finish (write ready invoke (by omega) source (by rw [d.property]; decide))
    handler.control handler.ctrl.entry
  intro back z ok returned spills kept
  exact sighashStatus handler.links (caller.keep spills)
    (BaseOp.Write.finish handler.links.entry.toLayout handler.control.finish.image call returned
      (fun i lo hi => kept i lo (by omega)))

theorem BaseHandler.sighashFailed
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v t e.start b 423)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (same : SighashWrites t a m)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+423) a false) :
    e.result none s := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := abi.machine
  have changed : MachineUpdate e.v a m := fun i away => same i (by omega)
  have saved := caller.keep (a := a) fun i spill => same i (by omega)
  have stop := sighashStatus handler.links saved answer
  have finish := handler.control.finish
  have failed := stop.failed finish.status finish.image (by decide) (by decide)
  exact ⟨a, failed.free finish.status finish.exit finish.image, changed.kept ready.kept, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
