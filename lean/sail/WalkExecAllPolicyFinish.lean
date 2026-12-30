import WalkExecAllBaseSource

/-! A policy check can finish at either status branch without a cell write.
  A successful check continues from the already advanced reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu}
  {m : RAM} {lengths storage slots pos cursor : Nat}
  {work : Work} {calls : UInt32} {rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteState.policyFinish {ok : Bool}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (status : AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner
      (stepStatus ok.toNat)) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (if ok then some st else none)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have code := handler.control
  cases ok
  · have failed := (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
      code.finish.status code.finish.exit code.finish.image
    exact Link.ThroughMemory.done ⟨m, failed, ready.kept, by simp⟩
  have loop := status.more code.driver.status code.driver.image
  have walk := loop.cursor code.driver handler.ctrl.entry ready.state
  exact Link.ThroughMemory.done ⟨m, _, _, cursor, ⟨⟨walk, ready.frames⟩, ready.root,
    ready.bound, ready.head, ready.idle, ready.stream, ready.remaining, ready.words, ready.kept,
    ready.metadata⟩, ready.backed, ready.cells⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
