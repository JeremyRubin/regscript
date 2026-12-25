import WalkExecAllTimelockRead
import WalkExecAllTimelockModel
import WalkExecAllServiceInitial

/-! Read the original transaction fields after the operand helper, then
  return through the policy status check. No cell or stream is written. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t : Registers}
  {z m : RAM} {lengths storage slots pos cursor : Nat}
  {work : Work} {calls : UInt32} {rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem WriteState.timelockInput {svc : Link.Services} {ctx : VM.Context}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (installed : InstalledServices e svc ctx) (machine : t 10 = e.v 10) :
    ∃ table, readLE m 8 (t 10+8) = table ∧ PolicyOp.Timelock.Input e.domain m table ctx := by
  rw [machine]
  refine ⟨_, read_same _ _ (fun i lo hi => ready.metadata.pointer i (.inl ⟨lo,hi⟩)),
    installed.context.keep ?_⟩
  intro i lo hi
  obtain ⟨live, away⟩ := installed.table.safe i (by omega)
  exact ready.kept i live away

theorem WriteState.timelockFinish {ok : Bool}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner)
    (spills : WalkSpills e.v m z)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+538) m ok) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (if ok then some st else none)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have code := handler.control
  have status := caller.verifyStatus code.effect spills answer
  cases ok
  · have failed := (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
      code.finish.status code.finish.exit code.finish.image
    exact Link.ThroughMemory.done ⟨m, failed, ready.kept, by simp⟩
  have loop := status.more code.driver.status code.driver.image
  have walk := loop.nested code.driver handler.ctrl.entry ready.state (by simp)
  exact Link.ThroughMemory.done ⟨m, _, _, cursor, ⟨⟨walk, ready.frames⟩, ready.root,
    ready.bound, ready.head, ready.idle, ready.stream, ready.remaining, ready.words, ready.kept,
    ready.metadata⟩, ready.backed, ready.cells⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
