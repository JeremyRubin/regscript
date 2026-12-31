import ExecSegmentPluralMemory
import WalkExecAllBaseSource
import WalkExecAllPushWrites
import WalkExecAllSegmentPop

/-! Separate the returned descriptors in the caller's scratch area
  from the live count update. Reading a plural segment preserves the
  reader, receipt and control state while shortening bank zero. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots pos cursor policy take reader writer cell : Nat}
  {site : BatchId.Site} {sites : BaseSites} {st : State} {scope : Scope} {rest : Bytes}
  {work : Work} {calls : UInt32} {v : Registers} {n k : Nat} {m a : RAM}
  {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}

private theorem countWrites
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (same : ∀ i, i < poolBase e.v+12 ∨ poolBase e.v+16 ≤ i → a i = m i) :
    PushWrites e (e.v 2) a m := by
  unfold poolBase at same
  have entry := handler.ctrl.entry
  have := entry.machine
  have := entry.high
  have := entry.top
  have := handler.space.wire
  have := handler.space.rom
  have := handler.space.cells
  have := handler.origin
  refine ⟨Nat.le_refl _, fun i _ _ apart => same i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i lo hi => same i (by omega)
  · exact fun i lo hi => same i (by omega)
  · exact fun i lo hi => same i (by omega)
  · exact fun i region => same i (by omega)
  exact fun i byte _ => same i (by have := byte.stack; omega)

theorem WriteState.segmentPop
    (ready : WriteState e lengths storage scope pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (head : st.banks = bank::banks) (bound : k ≤ bank.values.length)
    (scratch : e.v 2-writerDepth ≤ v 12 ∧ v 12+1024 ≤ e.v 2)
    (baseLo : e.v 2-writerDepth ≤ SegmentOp.bottom v) (above : v 2 ≤ v 12)
    (small : n+k ≤ 64)
    (writes : SegmentOp.PluralWrites v (poolBase e.v) n k a m)
    (count : readLE a 4 (poolBase e.v+12) = bank.values.length-k) :
    WriteState e lengths storage scope pos rest
      {st with banks := {bank with values := bank.values.take (bank.values.length-k)}::banks}
      a work calls cursor := by
  have := handler.space.room
  unfold SegmentOp.bottom at baseLo
  let z : RAM := fun i =>
    if (i < v 12+16*n ∨ v 12+16*(n+k) ≤ i) ∧
        (i < SegmentOp.bottom v ∨ v 2 ≤ i) then m i else a i
  have entry := handler.ctrl.entry
  have staged := ready.scratch (z := z) entry handler.space handler.arena handler.origin
    (fun i away => if_pos (by unfold SegmentOp.bottom; omega))
  have same (i : Nat) (away : i < poolBase e.v+12 ∨ poolBase e.v+16 ≤ i) : a i = z i := by
    unfold z
    split
    · rename_i kept
      exact writes i kept.1 away kept.2
    rfl
  have cells := staged.cells.popped entry handler.space handler.arena head bound same count
  have changed := countWrites handler same
  obtain ⟨frames, idle⟩ := changed.live staged.frames staged.idle
  have counters := staged.words.keep (fun i lo hi => changed.machine i (by omega) (by omega))
  have metadata := staged.metadata.keep (fun i field => changed.machine i (by omega) (by omega))
    (fun i relevant => changed.stack i (by omega) (by omega) (by omega))
    (staged.metadata.active.keep (fun i lo hi => changed.machine i (by omega) (by omega))
      changed.caller)
    (staged.metadata.cache.machine changed.machine)
  exact ⟨changed.executed staged.state, frames, staged.root, staged.head, idle,
    staged.stream.keep (fun i lo hi => changed.machine i (by omega) (by omega)),
    staged.remaining, staged.bound,
    ⟨counters.spent, counters.remaining, counters.dispatched, counters.hashCalls, counters.hashBlocks⟩,
    fun i live away => (changed.caller i live away).trans (staged.kept i live away),
    metadata, staged.backed, cells⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
