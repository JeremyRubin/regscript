import WalkExecAllChainOperand
import WalkExecAllPathModel
import ExecHashPathStream
import WalkExecAllValueWriter
import WalkExecAllReadMemory
import ExecHashWrite
import Link.Digest

/-! The stream cursor and meter may change before hashing. A
  borrowed PATH value survives both writes, even when it aliases
  another input or is the value eventually passed to the writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start pc p q sib : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {pre node siblings rest xs ys : Bytes}
  {b preSel indexSel mode packed sel : UInt8} {index width size depth leaf : Nat}

structure PathBytes (e : Main) (m : RAM) (p : Nat) (xs : Bytes) : Prop where
  borrow : SourceOp.Borrow e.domain m p xs
  writer : ∀ u, WriterSource e u p xs
  outside : ∀ i, p ≤ i → i < p+xs.length →
    (i < e.v 2-execStackDepth ∨ e.v 2+10590 ≤ i) ∧
    (i < e.v 10+16 ∨ e.v 10+24 ≤ i) ∧ (i < e.v 10+56 ∨ e.v 10+64 ≤ i)

theorem PathBytes.keep (value : PathBytes e m p xs)
    (same : ∀ i, (i < e.v 2-execStackDepth ∨ e.v 2+10590 ≤ i) →
      (i < e.v 10+16 ∨ e.v 10+24 ≤ i) → (i < e.v 10+56 ∨ e.v 10+64 ≤ i) → a i = m i) :
    PathBytes e a p xs := by
  refine ⟨value.borrow.keep ?_, value.writer, value.outside⟩
  intro i lo hi
  obtain ⟨stack,meter,stream⟩ := value.outside i lo hi
  exact same i stack meter stream

theorem PathBytes.safe (value : PathBytes e m p xs) (abi : BaseArgs e.v v e.start b)
    (nonempty : xs.length ≠ 0) : p+xs.length ≤ HashOp.base v ∨ v 2 ≤ p := by
  have := abi.sp
  have := (value.outside p (by omega) (by omega)).1
  by_cases clear : p+xs.length ≤ e.v 2-execStackDepth ∨ e.v 2+10590 ≤ p
  · unfold HashOp.base; omega
  have := (value.outside (e.v 2-execStackDepth) (by omega) (by omega)).1
  omega

theorem SourcePointer.countersClear
    (pointer : SourcePointer e a lengths storage st xs p)
    (cells : Cells e lengths storage st a)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell) :
    p+xs.length ≤ e.v 10+16 ∨ e.v 10+64 ≤ p := by
  have entry := handler.ctrl.entry
  rcases pointer.source with direct | stored
  · have outside := handler.arena.safe.2
    have := handler.space.rom
    have := handler.rom
    have := entry.top
    have := entry.high
    have := entry.machine
    unfold workspaceSize at outside
    unfold DirectPointer at direct
    omega
  obtain ⟨id, bank, j, c, next, found, live, src, address⟩ := stored
  obtain ⟨b, first, data, decl⟩ := cells.rows.row id bank found
  let i := Deque.index first j b.capacity
  have valid : i < b.capacity := SourceOp.wrapped.small data.row.cursor
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp live).choose data.row.live)
  have fits := cells.fits bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? live)
  rw [data.shape] at fits
  have here : p = SourceOp.payloadPtr b lengths (SourceOp.slotPtr storage b i) := by
    unfold i
    rw [address]
    unfold SourceOp.payloadPtr SourceOp.slotPtr
    rw [← src.offset, ← src.capacity, ← src.start, ← src.width, ← src.stride,
      data.row.offset, data.row.capacity, data.row.start, data.row.width, data.row.stride]
  obtain ⟨lo, hi⟩ := (cells.rows.placement decl).slot (storage := storage) valid
  have endPtr : p+xs.length ≤ SourceOp.slotPtr storage b i + b.stride := by
    rw [here]
    exact data.slotBound fits
  have := cells.backing.machine
  unfold SourceOp.payloadPtr at here
  split at here <;> omega

theorem HashSpan.pathBytes {offset : Nat} (span : HashSpan e lengths storage st v m offset p xs)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell) :
    PathBytes e m p xs := by
  obtain ⟨_, cells, source⟩ := span.origin
  refine ⟨span.borrow, fun _ => source.writerSource cells handler.rom, ?_⟩
  have := source.countersClear cells handler
  obtain ⟨frame, meter⟩ := span.valid
  unfold SourceOp.MeterClear at meter
  exact fun i lo hi => by omega

theorem WriteState.pathBytes (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (len : Nat) :
    PathBytes e m (readLE e.initial 8 (e.v 10+40)+cursor) (st.stream.take len) := by
  obtain ⟨_, _, _, borrow, safe⟩ := ready.streamView
  refine ⟨borrow.take len, ?_, ?_⟩
  · exact fun _ _ => .inr (.inr (.inr (.inl fun i lo hi =>
      safe i lo (by rw [List.length_take] at hi; omega))))
  intro i lo hi
  have data := (safe i lo (by rw [List.length_take] at hi; omega)).1
  have := data.machine
  exact ⟨by have := data.stack; omega, by omega, by omega⟩

def PathSlotWrites (e : Main) (v : Registers) (slot : Nat) (a m : RAM) :=
  ∀ i, (i < HashOp.base v+slot ∨ HashOp.base v+slot+16 ≤ i) →
    (i < e.v 10+56 ∨ e.v 10+64 ≤ i) → a i = m i

variable {slot offset : Nat}

theorem PathSlotWrites.bytes (same : PathSlotWrites e v slot a m)
    (abi : BaseArgs e.v v e.start b) (inside : slot+16 ≤ 1240)
    (value : PathBytes e m p xs) : PathBytes e a p xs := by
  have := abi.sp
  exact value.keep fun i stack _ => same i (by unfold HashOp.base; omega)

theorem PathSlotWrites.word (same : PathSlotWrites e v slot a m)
    (abi : BaseArgs e.v v e.start b) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (inside : offset+8 ≤ 1240) (apart : offset+8 ≤ slot ∨ slot+16 ≤ offset)
    (old : readLE m 8 (HashOp.base v+offset) = p) : readLE a 8 (HashOp.base v+offset) = p := by
  have := abi.sp
  have := entry.top
  have := entry.high
  have := entry.machine
  exact (read_same _ _ fun i lo hi => same i (by omega) (by unfold HashOp.base at hi; omega)).trans old

theorem PathSlotWrites.spills (same : PathSlotWrites e v slot a m)
    (abi : BaseArgs e.v v e.start b) (entry : DequeCaller e.domain e.v e.caller e.pc)
    (room : execStackDepth ≤ e.v 2) (inside : slot+16 ≤ 1240) : WalkSpills e.v a m := by
  have := abi.sp
  have := entry.top
  have := entry.high
  have := entry.machine
  exact fun i area => same i (by unfold HashOp.base; omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
