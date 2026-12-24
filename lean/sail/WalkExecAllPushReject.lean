import WalkExecAllPushEntry
import PushRun

/-! Rejected destination-15 MOVEs return through the policy and
  walker epilogues. Empty pools do not spill. Other refusals write
  sixteen stack bytes immediately below the policy frame. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor : Nat} {st : State} {k : Scope}
  {s : Cpu} {a m z r : RAM} {w t u : Registers} {work : Work} {calls : UInt32}
  {policy push ptr take reader operand source writer cell : Nat}
  {l : BatchId.Site} {xs rest : Bytes} {sel : UInt8}

theorem Paid.rejectPush
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos 0xbf (0x15::sel::rest)
      st s a z work calls cursor w)
    (address : e.addr = 0x1b078)
    (code : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (linked : PolicyOp.Move.Linked e.text e.bytes policy operand source writer cell)
    (writes : RangeWrites e.v m a)
    (hit : MoveAtPush e.text e.domain s e.v w t u e.caller e.pc e.site e.owner e.start policy push
      m ptr xs)
    (result : Batch.CallResult e.text e.domain s u (policy+842) r false)
    (keep : ∀ i, i < PushOp.base u ∨ u 2 ≤ i → r i = m i) :
    e.result none s := by
  have sp := hit.inner.sp
  have := hit.stack
  unfold PolicyOp.base at sp
  rw [address] at code
  have status := hit.returned code.effect linked result
    (fun i live => keep i (by omega)) (fun i lo hi => keep i (by unfold PolicyOp.base at lo; omega))
  have failure := status.failed code.finish.status code.finish.image (by decide) (by decide)
  have spills : StoreWrites e.v e.workspace e.width r m := by
    intro i away _ _ _ _ _
    exact keep i (by unfold PushOp.base; omega)
  exact ⟨_, failure.free code.finish.status code.finish.exit code.finish.image,
    paid.before.kept.store (spills.trans writes.store), by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
