import WalkExecAllExtensionEntry
import WalkExecStringReturn

/-! Instructions without a register result return their status directly
  through the extension epilogue and the packed call continuation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.extensionStatus
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (frame : ExtensionOp.Frame e.domain t u (e.start+144) m)
    (hit : Link.AtPC e.text e.domain s fuel (ext+502) u m) :
    AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner (stepStatus (u 10)) := by
  obtain ⟨v, saved, value, done⟩ := frame.finish layout handler.move.image hit
  rw [← value]
  exact caller.packedStatus handler.links.exit saved done

theorem BaseHandler.extensionReject
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (frame : ExtensionOp.Frame e.domain t u (e.start+144) m)
    (status : u 10 = 0) (hit : Link.AtPC e.text e.domain s fuel (ext+502) u m)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m) :
    e.result none s := by
  have returned := handler.extensionStatus layout caller frame hit
  rw [status] at returned
  have finish := handler.control.finish
  have failed := returned.failed finish.status finish.image (by decide) (by decide)
  exact ⟨m, failed.free finish.status finish.exit finish.image, kept, by simp⟩

theorem BaseHandler.extensionAccept
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (frame : ExtensionOp.Frame e.domain t u (e.start+144) m)
    (status : u 10 = 1) (hit : Link.AtPC e.text e.domain s fuel (ext+502) u m)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor) :
    e.live (invariant e (Cells e lengths storage)) k pos rest st s := by
  have returned := handler.extensionStatus layout caller frame hit
  rw [status] at returned
  have code := handler.control.driver
  have loop := returned.more code.status code.image
  have walk := loop.cursor code handler.ctrl.entry ready.state
  exact ⟨m, work, calls, cursor, ⟨⟨walk, ready.frames⟩, ready.root, ready.bound, ready.head,
    ready.idle, ready.stream, ready.remaining, ready.words, ready.kept, ready.metadata⟩,
    ready.backed, ready.cells⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
