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
  refine ⟨read_same _ _ (fun i lo hi => ready.metadata.pointer i (.inl ⟨lo,hi⟩)), len,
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

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.consume
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (abi : BaseArgs e.v t e.start b) {p n : Nat} (ok : n ≤ st.stream.length) :
    WriteState e lengths storage k pos rest {st with stream := st.stream.drop n}
      (BaseOp.ReadStream.after t m p cursor n st.stream.length) work calls (cursor+n) := by
  let z := BaseOp.ReadStream.after t m p cursor n st.stream.length
  let localRAM : RAM := fun i => if i < e.v 10+56 ∨ e.v 10+64 ≤ i then z i else m i
  have entry := handler.ctrl.entry
  have := abi.machine
  have := abi.sp
  have := handler.space.room
  have current := ready.scratch (z := localRAM) entry handler.space handler.arena handler.origin
    (by
      intro i area
      unfold localRAM
      split
      · rename_i away
        exact BaseOp.ReadStream.outside i (by unfold BaseOp.base; omega) (by omega)
      rfl)
  have same : CursorWrites e.v z localRAM := fun _ away => (if_pos away).symm
  have advanced : readLE z 8 (e.v 10+56) = cursor+n := by
    rw [← abi.machine]
    exact BaseOp.ReadStream.cursor (by rw [abi.machine, ready.stream.size, ready.remaining.size]) ok
  obtain ⟨frames, idle⟩ := same.live entry current.frames current.idle
  exact ⟨same.executed entry current.state, frames, current.root, current.head, idle,
    same.stream current.stream advanced, current.remaining.drop ok, current.bound,
    same.words current.words _, same.kept current.kept, same.metadata entry current.metadata,
    current.backed, same.cells entry handler.arena current.cells _⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
