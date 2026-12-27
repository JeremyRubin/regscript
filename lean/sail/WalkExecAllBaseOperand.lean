import WalkExecAllBaseMemory
import WalkExecAllBaseSource

/-! Resolve a selector at any scanned operand position in the base
  switch. The cursor advance and the returned descriptor are the
  only writes. The operand remains live across later reads. -/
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

variable {prior tail : Bytes} {offset ret n : Nat}

def BaseScratch (t : Registers) (offset : Nat) (a m : RAM) :=
  ∀ i, (i < BaseOp.base t+offset ∨ BaseOp.base t+offset+16 ≤ i) →
    (i < t 11+16 ∨ t 11+24 ≤ i) → a i = m i

structure BaseSpan (e : Main) (t : Registers) (m : RAM) (offset ptr : Nat) (xs : Bytes) : Prop where
  pointer : readLE m 8 (BaseOp.base t+offset) = ptr
  size : readLE m 8 (BaseOp.base t+offset+8) = xs.length
  borrow : SourceOp.Borrow e.domain m ptr xs
  stack : ptr+xs.length ≤ BaseOp.base t ∨ t 2 ≤ ptr
  reader : ptr+xs.length ≤ t 11 ∨ t 11+24 ≤ ptr
  small : xs.length ≤ 520

theorem BaseSpan.keep (span : BaseSpan e t m offset ptr xs)
    (same : ∀ i, BaseOp.base t+offset ≤ i → i < BaseOp.base t+offset+16 → a i = m i)
    (outside : ∀ i, (i < BaseOp.base t ∨ t 2 ≤ i) →
      (i < t 11+16 ∨ t 11+24 ≤ i) → a i = m i) :
    BaseSpan e t a offset ptr xs := by
  have := span.stack
  have := span.reader
  refine ⟨?_, ?_, span.borrow.keep (fun i lo hi => outside i (by omega) (by omega)),
    span.stack, span.reader, span.small⟩
  · refine (read_same _ _ ?_).trans span.pointer
    exact fun i lo hi => same i lo (by omega)
  refine (read_same _ _ ?_).trans span.size
  exact fun i lo hi => same i (by omega) (by omega)

def BaseOperand (e : Main) (s : Cpu) (t : Registers) (m : RAM)
    (offset ret total : Nat) (tail : Bytes) (value : Option Bytes) :=
  ∃ a u n, BaseScratch t offset a m ∧
    OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) total a tail ∧
    BaseOp.ByteCaller e.domain t u (e.start+248) a ∧ u 10 = value.isSome.toNat ∧
    Link.AtPC e.text e.domain s n ret u a ∧
    match value with
    | none => True
    | some xs => ∃ ptr, BaseSpan e t a offset ptr xs

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.prefixSource
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b args rest s w t q m (Batch.unitCost work) (calls+1))
    (shape : args++rest = prior++tail)
    (same : ∀ i, (i < BaseOp.base t ∨ t 2 ≤ i) → (i < t 11+16 ∨ t 11+24 ≤ i) → h i = m i)
    (reader : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) (pos+1+(args++rest).length) h tail)
    (target : u 10 = t 10) (inside : BaseOp.base t ≤ u 12 ∧ u 12+16 ≤ t 2)
    (input : SourceOp.Args u ret sel)
    (hit : Link.AtPC e.text e.domain s fuel sites.source u h) :
    BaseSource e s t u ret h (SourceOp.value (dispatchState st).registers
      (dispatchState st).banks k.ids.head? sel) := by
  have entry := handler.ctrl.entry
  have := initial.abi.sp
  have := initial.abi.reader
  have := initial.active.stack.top
  have := entry.top
  have := entry.high
  have := entry.machine
  have step : ReadStep e.v h m := fun i area rd _ => same i (by omega) (by omega)
  have state := initial.state
  have cursorEq := reader.pos
  rw [shape] at state cursorEq
  rw [initial.abi.reader, List.length_append, ← Nat.add_assoc, Nat.add_sub_cancel] at cursorEq
  have next := readArgs state entry handler.origin handler.space step
    (state.budget.keep (fun i lo _ => same i (by omega) (by omega))) cursorEq
  have cells : Cells e lengths storage (dispatchState st) h :=
    handler.ctrl.keep (cost := 1) (ticks := 1) paid.data.2
      (step.range.trans before.control.range)
      (by rw [← paid.before.balance]; have := paid.funded; omega)
  have ordinal : currentOrdinal e.v h = k.ids.head? := by
    have eq (n : Nat) : readLE h 1 (e.v 10+n) = readLE m 1 (e.v 10+n) :=
      read_same _ _ fun i lo _ => same i (by omega) (by omega)
    rw [← paid.before.walk.2.ordinal paid.before.idle, ← before.ordinal entry,
      currentOrdinal, currentOrdinal, eq, eq]
  exact handler.source cells next ordinal initial.abi target inside input hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
