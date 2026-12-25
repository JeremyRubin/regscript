import WalkExecAllStreamCursor
import WalkExecAllBaseSource
import ExecReadStream

/-! The returned span occupies local scratch. Isolate those stores
  from the single write to Machine.stream and keep the unread suffix
  in the original caller memory. -/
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

theorem WriteState.streamView
    (ready : WriteState e lengths storage k pos rest st m work calls cursor) :
    let p := readLE e.initial 8 (e.v 10+40)
    readLE m 8 (e.v 10+40) = p ∧ e.length = cursor+st.stream.length ∧
    (st.stream ≠ [] → p ≠ 0) ∧ SourceOp.Borrow e.domain m (p+cursor) st.stream ∧
    (∀ i, p+cursor ≤ i → i < p+cursor+st.stream.length → CallerByte e.v e.workspace e.width i ∧
      (i < bankBase e.workspace e.width e.owner ∨
        bankBase e.workspace e.width e.owner+storageBytes e.dir ≤ i)) := by
  intro p
  have len := ready.remaining.size
  have protectedBytes := ready.remaining.safe
  rw [len, ← Nat.add_assoc] at protectedBytes
  refine ⟨read_same _ _ (fun i lo hi => ready.metadata.pointer i (.inr (.inl ⟨lo,hi⟩))), len,
    fun live => ready.remaining.nonnull (by have := List.length_pos_iff.mpr live; omega),
    ?_, protectedBytes⟩
  have value := ready.remaining.payload.keep (a := m) (fun i lo hi =>
    let safe := protectedBytes i lo hi
    ready.kept i safe.1 safe.2)
  have room := ready.remaining.room
  rw [len, ← Nat.add_assoc] at room
  exact ⟨room, value.mapped, value.bytes⟩

private theorem LiveStream.drop {n : Nat} (live : LiveStream e cursor xs)
    (ok : n ≤ xs.length) : LiveStream e (cursor+n) (xs.drop n) := by
  have bytes := live.payload
  rw [← List.take_append_drop n xs] at bytes
  have tail := bytes.split.2
  rw [List.length_take, Nat.min_eq_left ok, Nat.add_assoc] at tail
  refine ⟨by rw [live.size, List.length_drop]; omega, live.nonnull, live.room, tail, ?_⟩
  exact fun i lo hi => live.safe i (by omega) hi

theorem WriteState.update {next hashCalls hashBlocks : Nat}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (same : MachineUpdate e.v z m)
    (advanced : readLE z 8 (e.v 10+56) = next)
    (remaining : LiveStream e next xs) {curve : VM.Domain} (active : ActiveCurve e z curve)
    {cache : CSource.Sighash.Cache} (current : SighashCache e.domain e.v z cache)
    (words : ResultWords e.v e.initial e.budget
      {st with stream := xs, curve, cache, hashCalls, hashBlocks} z) :
    WriteState e lengths storage k pos rest {st with stream := xs, curve, cache, hashCalls, hashBlocks}
      z work calls next := by
  obtain ⟨frames, idle⟩ := same.live entry ready.frames ready.idle
  exact ⟨same.executed entry ready.state, frames, ready.root, ready.head, idle,
    same.stream ready.stream advanced, remaining, ready.bound,
    words, same.kept ready.kept, same.metadata entry ready.metadata active current,
    ready.backed, same.cells entry arena ready.cells _ _ _ _ _⟩

theorem WriteState.cached {cache : CSource.Sighash.Cache}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (same : SighashWrites e.v z m) (current : SighashCache e.domain e.v z cache) :
    WriteState e lengths storage k pos rest {st with cache} z work calls cursor := by
  have update : MachineUpdate e.v z m := fun i away => same i (by omega)
  exact ready.update entry arena update
    ((read_same _ _ fun i lo hi => same i (by omega)).trans ready.stream.position) ready.remaining
    (ready.metadata.active.keep (fun i lo hi => same i (by omega))
      (update.kept (fun _ _ _ => rfl)))
    current (update.words ready.words (fun i lo hi => same i (by omega)) _ _ _)

/-- On success only the local result and Machine.stream.pos may
    change after charging. First separate the stack stores, then
    transport the live memory and writer state across the cursor. -/
theorem WriteState.consume {n : Nat}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x1b078) (ok : n ≤ st.stream.length)
    (outside : ∀ i, (i < e.v 2-writerDepth ∨ e.v 2 ≤ i) →
      (i < e.v 10+56 ∨ e.v 10+64 ≤ i) → z i = m i)
    (advanced : readLE z 8 (e.v 10+56) = cursor+n) :
    WriteState e lengths storage k pos rest {st with stream := st.stream.drop n}
      z work calls (cursor+n) := by
  let localRAM : RAM := fun i => if i < e.v 10+56 ∨ e.v 10+64 ≤ i then z i else m i
  have current := ready.scratch (z := localRAM) entry space arena origin (by
    intro i area
    unfold localRAM
    split
    · exact outside i area (by assumption)
    rfl)
  have update : MachineUpdate e.v z localRAM := fun _ away => (if_pos away.2.1).symm
  exact current.update entry arena update advanced (current.remaining.drop ok)
    (current.metadata.active.keep (fun i lo hi => (if_pos (by omega)).symm)
      (update.kept (fun _ _ _ => rfl)))
    (current.metadata.cache.keep fun i lo hi => (if_pos (by omega)).symm)
    (update.words current.words (fun i lo hi => (if_pos (by omega)).symm) _ _ _)

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.consume
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (abi : BaseArgs e.v t e.start b) {p n : Nat} (ok : n ≤ st.stream.length) :
    WriteState e lengths storage k pos rest {st with stream := st.stream.drop n}
      (BaseOp.ReadStream.after t m p cursor n st.stream.length) work calls (cursor+n) := by
  have := abi.machine
  have := abi.sp
  have := handler.space.room
  refine ready.consume handler.ctrl.entry handler.space handler.arena handler.origin ok ?_ ?_
  · exact fun i area away => BaseOp.ReadStream.outside i (by unfold BaseOp.base; omega) (by omega)
  rw [← abi.machine]
  exact BaseOp.ReadStream.cursor (by rw [abi.machine, ready.stream.size, ready.remaining.size]) ok

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
