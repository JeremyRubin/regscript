import WalkExecAllStreamOp
import WalkExecAllPairWrite

/-! Witness bytes and policy scratch at the point of a stream read. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

/-- Even a rejected argument may have spent work or consumed a
    CompactSize prefix. The frame spills and caller data survive. -/
def StreamChanges (t : Registers) (z m : RAM) :=
  ∀ i, (i < PolicyOp.base t ∨ t 2 ≤ i) →
    (i < t 10+56 ∨ t 10+64 ≤ i) → (i < t 10+16 ∨ t 10+24 ≤ i) → z i = m i

/-- Outside the scratch and cursor the receipt is the only write.
    This applies in either order of reading and charging. -/
def StreamStores (t : Registers) (z m : RAM) :=
  ∀ i, (i < PolicyOp.base t ∨ t 2 ≤ i) → (i < t 10+56 ∨ t 10+64 ≤ i) → z i = m i

theorem StreamStores.charge (same : StreamStores t z m) (work : Work) :
    StreamStores t (receipt t z work) (receipt t m work) := by
  intro i area pos
  simp only [receipt, storeLE, same i area pos]

theorem StreamStores.changes (same : StreamStores t z (receipt t m work)) :
    StreamChanges t z m :=
  fun i area pos fee => (same i area pos).trans (receipt_outside _ _ _ _ fee)

variable {kind : UInt8} {n : Nat}
  (op : StreamOp e lengths storage k pos b kind rest st a work calls cursor w t m)

include op

theorem StreamOp.view :
    let p := readLE e.initial 8 (e.v 10+40)
    StreamView e.domain t m p e.length cursor st.stream ∧ p+e.length < 2^64 ∧
      (∀ i, p+cursor ≤ i → i < p+e.length →
        (i < PolicyOp.base t ∨ t 2 ≤ i) ∧ (i < t 10 ∨ t 10+352 ≤ i)) := by
  intro p
  obtain ⟨ptr, total, _, data, _⟩ := op.ready.streamView
  refine ⟨⟨⟨by rw [op.machine]; exact op.ready.stream.size,
    by rw [op.machine]; exact op.ready.stream.position⟩, by rw [op.machine]; exact ptr,
    op.ready.remaining.nonnull, total, data.mapped, Nat.le_of_lt data.room, data.bytes⟩,
    op.ready.remaining.room, ?_⟩
  intro i lo hi
  have byte := (op.ready.remaining.safe i lo hi).1
  have := byte.machine
  have := byte.stack
  have := op.sp
  have := op.machine
  unfold PolicyOp.base
  omega

theorem StreamOp.spills (entry : DequeCaller e.domain e.v e.caller e.pc)
    (same : StreamChanges t z m) : WalkSpills e.v z m := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := op.sp
  have := op.machine
  exact fun i live => same i (by omega) (by omega) (by omega)

theorem StreamOp.reject
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (code : ControlCode e.text e.bytes e.addr e.site e.start site policy take reader)
    (same : StreamChanges t z m)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+357) z false) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s none
      (e.live (invariant e (Cells e lengths storage)) k (pos+2) rest) := by
  have status := op.caller.packedPolicyStatus code.effect (op.spills entry same) answer
  have failed := status.failed code.finish.status code.finish.image (by decide) (by decide)
  refine Link.ThroughMemory.done ⟨z,
    failed.free code.finish.status code.finish.exit code.finish.image, ?_, by simp⟩
  intro i byte away
  have := op.sp
  have := op.machine
  have := byte.machine
  have := byte.stack
  exact (same i (by unfold PolicyOp.base; omega) (by omega) (by omega)).trans
    (op.ready.kept i byte away)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
