import WalkExecAllSegmentCall
import WalkExecAllSegmentDebit

/-! Check the encoded selector count and the first segment fee.
  An empty list returns a zero count immediately. Otherwise the
  charged state enters the loop with no descriptors yet written. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Verifier CSource.Charge SegmentOp

variable {e : Main} {v t : Registers} {s : Cpu} {m a : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {b : UInt8} {rest : Bytes}

theorem BaseHandler.segmentStart
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : SegmentOp.Layout (loadLinked e.text 0) start)
    (charge : ChargeCode (loadLinked e.text 0) start)
    (abi : BaseArgs e.v t e.start b) (args : SegmentCall e v t)
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor [])
    (frame : SegmentOp.Frame e.domain v (put v 2 (SegmentOp.base v)) pc m)
    (hit : Link.AtPC e.text e.domain s fuel (start+14) (put v 2 (SegmentOp.base v)) m)
    (lo : e.v 2-writerDepth ≤ SegmentOp.base v) :
    if 64 < v 14 ∨ st.remaining < VM.units (v 14) then SegmentFailed e s v pc a
    else if v 14 = 0 then
      SegmentReturn e s v pc lengths storage k pos rest a calls cursor (some ([],st))
    else ∃ z w n,
      SegmentState e v lengths storage k pos rest
        {st with remaining := st.remaining-VM.units (v 14)}
        z a (bodyCost work (VM.units (v 14))) calls cursor [] ∧
      SegmentOp.Live e.domain v w pc z 0 0 ∧ Link.AtPC e.text e.domain s n (start+62) w z := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := args.machine
  have := args.hi
  have := abi.sp
  have := handler.space.room
  have := frame.stack.top
  have buffer := args.buffer
  have dest := args.dest
  have sp := args.sp
  unfold BaseOp.base at buffer dest sp
  have machine := current.machine handler args.toSegmentArgs
  have answer := charge.enter layout handler.move.image hit frame machine
    (by have := machine.room; omega) (by omega) (by omega)
  have balance := current.ready.state.budget.balance.symm.trans current.ready.words.remaining
  rw [balance] at answer
  split
  · rename_i bad
    rw [if_pos bad] at answer
    exact current.failed answer
  rename_i enough
  rw [if_neg enough] at answer
  split
  · rename_i empty
    rw [if_pos empty] at answer
    have stored := current.store (p := v 13) handler args.toSegmentArgs (by omega)
      (by omega) (.inr (by simp; omega)) 0
    exact ⟨_, _, stored, answer, read_store _ _ _ _ (by decide)⟩
  rename_i nonempty
  rw [if_neg nonempty] at answer
  have paid := current.debit (cost := VM.units (v 14)) handler args.toSegmentArgs (by omega)
  have stored := paid.store handler args.toSegmentArgs lo (by omega) (.inl (by omega)) (v 12+24)
  obtain ⟨n, w, live, next⟩ := answer
  exact ⟨_, w, n, stored, live, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
