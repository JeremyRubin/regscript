import WalkExecAllHashEntry
import WalkExecAllHashHeader
import WalkExecAllSegmentInput

/-! Resolve one operand of CHAIN or PATH. Retain the original source
  slot as well as its bytes. Later selectors may remove that slot from
  a deque without changing the bytes borrowed by this instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 750000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc offset p : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs tail : Bytes} {b sel : UInt8}

structure HashSpan (e : Main) (lengths storage : Nat) (st : State)
    (v : Registers) (m : RAM) (offset p : Nat) (xs : Bytes) : Prop where
  ptr : readLE m 8 (HashOp.base v+offset) = p
  size : readLE m 8 (HashOp.base v+offset+8) = xs.length
  borrow : SourceOp.Borrow e.domain m p xs
  small : xs.length ≤ 520
  valid : SegmentValid e p xs.length
  origin : ∃ a, Cells e lengths storage st a ∧ SourcePointer e a lengths storage st xs p

theorem HashSpan.keep (span : HashSpan e lengths storage st v m offset p xs)
    (slot : ∀ i, HashOp.base v+offset ≤ i → i < HashOp.base v+offset+16 → a i = m i)
    (value : ∀ i, p ≤ i → i < p+xs.length → a i = m i) :
    HashSpan e lengths storage st v a offset p xs :=
  ⟨(read_same _ _ fun i lo hi => slot i lo (by omega)).trans span.ptr,
    (read_same _ _ fun i lo hi => slot i (by omega) (by omega)).trans span.size,
    span.borrow.keep value, span.small, span.valid, span.origin⟩

theorem HashSpan.header (span : HashSpan e lengths storage st v m offset p xs)
    (abi : BaseArgs e.v v e.start b)
    (slot : ∀ i, HashOp.base v+offset ≤ i → i < HashOp.base v+offset+16 → a i = m i)
    (writes : HashOp.HeaderWrites v a m) : HashSpan e lengths storage st v a offset p xs := by
  have := abi.sp
  have := abi.reader
  exact span.keep slot (span.valid.keep fun i away _ =>
    writes i (by unfold HashOp.base; omega) (by omega))

def HashScratch (v : Registers) (offset : Nat) (a m : RAM) :=
  ∀ i, (i < HashOp.base v+offset ∨ HashOp.base v+offset+16 ≤ i) →
    (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

theorem HashScratch.writes (same : HashScratch v offset a m) (inside : offset+16 ≤ 1224) :
    HashOp.HeaderWrites v a m := fun i area => same i (by omega)

def HashOperand (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope)
    (pos : Nat) (tail : Bytes) (st : State) (work : Work) (calls : UInt32) (cursor : Nat)
    (v : Registers) (m : RAM) (offset pc : Nat) (out : Option Bytes) :=
  ∃ a t n, WriteState e lengths storage k pos tail st a work calls cursor ∧
    HashScratch v offset a m ∧ WalkSpills e.v a m ∧
    HashOp.Active e.domain v t (e.start+265) a ∧ t 10 = out.isSome.toNat ∧
    Link.AtPC e.text e.domain s n pc t a ∧
    ∀ xs, out = some xs → ∃ p, HashSpan e lengths storage st v a offset p xs

theorem BaseHandler.hashOperand
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos (sel::tail) st m work calls cursor)
    (frame : HashOp.Active e.domain v u (e.start+265) m)
    (link : u 1 = address pc) (machine : u 10 = v 10) (rd : u 11 = v 11)
    (out : u 12 = HashOp.base v+offset) (inside : offset+16 ≤ 1224)
    (hit : Link.AtPC e.text e.domain s fuel sites.operand u m) :
    HashOperand e s lengths storage k (pos+1) tail st work calls cursor v m offset pc
      (SourceOp.value st.registers st.banks k.ids.head? sel) := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have top := frame.stack.top
  have fits := frame.stack.fits 2
  have := abi.sp
  have := abi.reader
  obtain ⟨above, separate, header, wire, input⟩ := ready.hashRead handler abi
  have validPC : address pc < 2^64 := by
    rw [← link]
    exact PolicyOp.Size.AtWord.fits hit frame.stack.fits (fun i outside =>
      frame.fixed i (by simp [volatile]; omega) (by omega) (by simp [HashOp.slots]; omega)) 1
  obtain ⟨t, regs, current, selector, dest, next⟩ := handler.move.move.reader.enter
    image hit (by rw [rd]; exact header) wire (sel := sel) (bs := tail) (by rw [rd]; exact input)
  rw [rd] at next
  let mid := OperandReader.advance (v 11) (pos+(sel::tail).length) (sel::tail) 1 m
  have advance (i : Nat) (away : i < v 11+16 ∨ v 11+24 ≤ i) : mid i = m i :=
    store_outside _ _ _ _ i away
  have remaining : OperandReader (v 11) (e.caller 11+(e.activation.origin e.dir)) (pos+(sel::tail).length)
      mid tail := input.skip (k := 1) (by simp)
  have live : HashOp.Active e.domain v t (e.start+265) mid :=
    frame.keep regs (fun i _ hi => advance i (by omega))
  have target := (current.trans machine).trans abi.machine
  have scratch : e.v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ e.v 2 := by omega
  have state := ready.state
  rw [handler.origin] at state
  have := handler.space.rom
  have read : PolicyRead e.v mid m := fun i _ pos => advance i (by omega)
  have data := state.operandInputs (depth := writerDepth) entry handler.move.constants
    (handler.space.rom.imp (fun h => Nat.le_trans h (Nat.sub_le_sub_left
      (show writerDepth ≤ execStackDepth by decide) _)) And.left) read target scratch
  have args : SourceOp.Args t pc sel :=
    ⟨(regs 1 rfl).trans link, validPC, selector, by rw [target, entry.machine]; exact entry.room, by omega⟩
  have ordinal := ready.frames.ordinal ready.idle
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    have rejected := handler.ctrl.reads ready.cells read.range target scratch handler.move.select
      handler.access image next args data
    rw [ordinal, value] at rejected
    obtain ⟨n, r, held, zero, back⟩ := rejected
    have same : HashScratch v offset mid m := fun i _ => advance i
    obtain ⟨after, spills⟩ := ready.hashAdvance (pre := [sel]) handler abi remaining (same.writes inside)
    exact ⟨mid, r, n, after, same, spills, live.keep held (fun _ _ _ => rfl), zero, back,
      fun _ bad => nomatch bad⟩
  | some xs =>
    obtain ⟨ptr, ⟨n, r, held, one, back⟩, borrow, clear, pointer⟩ :=
      ready.cells.resolve entry handler.space handler.rom handler.arena handler.gap handler.endPtr
        (RangeWrites.refl _ _) ordinal value read.range target scratch handler.move.select
        handler.access image next args data
    rw [target] at clear
    let mem := SourceOp.output t ptr xs.length mid
    have saved (i : Nat) (outside : i < HashOp.base v+offset ∨ HashOp.base v+offset+16 ≤ i) :
        mem i = mid i := SourceOp.output.keep (by omega)
    have same : HashScratch v offset mem m := fun i area cursor =>
      (saved i area).trans (advance i cursor)
    have rest := remaining.keep (a := mem) fun i area => saved i (by omega)
    obtain ⟨after, spills⟩ := ready.hashAdvance (pre := [sel]) handler abi rest (same.writes inside)
    refine ⟨mem, r, n, after, same, spills, live.keep held (fun i lo hi => saved i (by omega)),
      one, back, ?_⟩
    intro ys eq
    cases eq
    have := borrow.room
    obtain ⟨address, size⟩ := SourceOp.output.fields (v := t) (m := mid)
      (show ptr < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [dest, out] at address size
    exact ⟨ptr, address, size, borrow, ready.cells.sourceBound handler.arena _ _ _ value,
      handler.segmentValid ready.cells pointer clear, m, ready.cells, pointer⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
