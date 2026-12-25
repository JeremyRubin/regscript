import WalkExecAllBaseSource
import WalkExecAllSliceEntry
import WalkExecAllWriteState

/-! A bank operation with no register result returns directly to the walker. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}

variable {s : Cpu}

theorem WriteState.bankSuccess
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (answer : PolicyOp.Answer e.text e.domain s v pc m true) :
    e.live (invariant e (Cells e lengths storage)) k pos rest st s := by
  have status := caller.status (fun _ _ => rfl) answer
  have code := handler.control.driver
  have loop := status.more code.status code.image
  have walk := loop.nested code handler.ctrl.entry ready.state (by simp)
  exact ⟨m, work, calls, cursor, ⟨⟨walk, ready.frames⟩, ready.root, ready.bound, ready.head,
    ready.idle, ready.stream, ready.remaining, ready.words, ready.kept, ready.metadata⟩,
    ready.backed, ready.cells⟩

theorem WriteState.bankFailure
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (answer : PolicyOp.Answer e.text e.domain s v pc m false) : e.result none s := by
  have status := caller.status (fun _ _ => rfl) answer
  have code := handler.control.finish
  have failed := status.failed code.status code.image (by decide) (by decide)
  exact ⟨m, failed.free code.status code.exit code.image, ready.kept, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
