import WalkExecAllBaseOperand

/-! Follow rs_operand through its tail call to rs_source. Each read
  advances a single selector, including when the lookup fails. -/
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

variable {prior tail : Bytes} {offset ret : Nat}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.operand
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b args rest s w t q m (Batch.unitCost work) (calls+1))
    (shape : args++rest = prior++(sel::tail))
    (same : ∀ i, (i < BaseOp.base t ∨ t 2 ≤ i) → (i < t 11+16 ∨ t 11+24 ≤ i) → h i = m i)
    (input : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) (pos+1+(args++rest).length)
      h (sel::tail))
    (active : BaseOp.ByteCaller e.domain t u (e.start+356) h)
    (link : u 1 = address ret) (machine : u 10 = t 10) (rd : u 11 = t 11)
    (out : u 12 = BaseOp.base t+offset) (inside : offset+16 ≤ 1584)
    (hit : Link.AtPC e.text e.domain s fuel sites.operand u h) :
    BaseOperand e s t h offset ret (pos+1+(args++rest).length) tail
      (SourceOp.value (dispatchState st).registers (dispatchState st).banks k.ids.head? sel) := by
  have entry := handler.ctrl.entry
  obtain ⟨_, above, room, apart⟩ := initial.readerSpace entry handler.space
  have := active.stack.top
  have := active.stack.fits 2
  have retFits : address ret < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs ⟨0, by decide⟩
    rw [← link, ← show word.toNat = u 1 from eq]
    exact word.isLt
  obtain ⟨v, regs, current, selector, dest, next⟩ := handler.move.move.reader.enter
    handler.move.image hit (by rw [rd]; exact initial.header) initial.wire
    (sel := sel) (bs := tail) (by rw [rd]; exact input)
  rw [rd] at next
  let len := pos+1+(args++rest).length
  let mid := OperandReader.advance (t 11) len (sel::tail) 1 h
  have advance (i : Nat) (away : i < t 11+16 ∨ t 11+24 ≤ i) : mid i = h i :=
    store_outside _ _ _ _ _ away
  have remaining : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) len mid tail :=
    input.skip (k := 1) (by simp)
  have abi : SourceOp.Args v ret sel :=
    ⟨(regs 1 rfl).trans link, retFits, selector, by omega, by omega⟩
  have live : BaseOp.ByteCaller e.domain t v (e.start+356) mid :=
    ⟨active.keep regs (fun i _ hi => advance i (by omega)), (regs 8 rfl).trans active.machine,
      (regs 9 rfl).trans active.dest, (regs 18 rfl).trans active.reader⟩
  have src := handler.prefixSource (prior := prior++[sel]) paid before initial
    (by rw [shape, List.append_assoc]; rfl)
    (fun i area cursor => (advance i cursor).trans (same i area cursor))
    remaining (current.trans machine) (by omega) abi next
  cases value : SourceOp.value (dispatchState st).registers (dispatchState st).banks
      k.ids.head? sel with
  | none =>
    rw [value] at src
    obtain ⟨_, r, keep, zero, back⟩ := src
    exact ⟨mid, r, _, fun i _ => advance i, remaining,
      ⟨live.keep keep (fun _ _ _ => rfl), (keep 8 rfl).trans live.machine,
        (keep 9 rfl).trans live.dest, (keep 18 rfl).trans live.reader⟩, zero, back, trivial⟩
  | some xs =>
    rw [value] at src
    obtain ⟨p, _, ⟨_, r, keep, one, back⟩, borrow, _, stack, cursor, small⟩ := src
    let mem := SourceOp.output v p xs.length mid
    have held (i : Nat) (area : i < BaseOp.base t+offset ∨ BaseOp.base t+offset+16 ≤ i) :
        mem i = mid i := SourceOp.output.keep (by omega)
    have := borrow.room
    obtain ⟨pointer, size⟩ := SourceOp.output.fields (v := v) (m := mid)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [dest, out] at pointer size
    exact ⟨mem, r, _, fun i area rd => (held i area).trans (advance i rd),
      remaining.keep (fun i live => held i (by unfold len at live; omega)),
      ⟨live.keep keep (fun i lo hi => held i (by omega)), (keep 8 rfl).trans live.machine,
        (keep 9 rfl).trans live.dest, (keep 18 rfl).trans live.reader⟩,
      one, back, p, pointer, size, borrow, stack, cursor, small⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
