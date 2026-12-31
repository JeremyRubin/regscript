import WalkExecAllSegmentCall
import WalkExecAllSegmentDebit

/-! Check the encoded selector count and the first segment fee.
  An empty list returns a zero count immediately. Otherwise the
  charged state enters the loop with no descriptors yet written. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

open Verifier CSource.Charge SegmentOp

variable {e : Main} {v t : Registers} {s : Cpu} {m a : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {rest : Bytes}

theorem BaseHandler.segmentStart {route : SegmentOp.Route}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (args : SegmentArgs e v)
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor [])
    (answer : Started route e.text e.domain s v pc start m work) :
    if 64 < v 14 ∨ st.remaining < VM.units (v 14) then SegmentFailed e s v pc a
    else if v 14 = 0 then
      SegmentReturn e s v pc lengths storage k pos rest a calls cursor (some ([],st))
    else ∃ z w n,
      SegmentState e v lengths storage k pos rest
        {st with remaining := st.remaining-VM.units (v 14)}
        z a (bodyCost work (VM.units (v 14))) calls cursor [] ∧
      SegmentOp.Live route e.domain v w pc z 0 0 ∧ Link.AtPC e.text e.domain s n (start+25) w z := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := args.machine
  have := args.hi
  have := args.destLo
  have := args.destHi
  have stack := args.stack
  unfold SegmentOp.bottom at stack
  have := handler.space.room
  have := args.floor
  have := args.above
  unfold Started at answer
  have balance := current.ready.state.budget.balance.symm.trans current.ready.words.remaining
  rw [balance] at answer
  split
  · rename_i bad
    rw [if_pos bad] at answer
    exact current.failed answer
  rename_i enough
  rw [if_neg enough] at answer
  have := route.form.bounds
  have reset (xs : State) (next : Work) (h : RAM)
      (r : SegmentState e v lengths storage k pos rest xs h a next calls cursor []) :
      SegmentState e v lengths storage k pos rest xs (resetCount route v h) a next calls cursor [] :=
    r.store (p := route.form.base v+route.form.delta) handler args (by unfold Form.base; omega)
      (by unfold Form.base; omega) (.inl (by unfold Form.base; omega)) 0
  split
  · rename_i empty
    rw [if_pos empty] at answer
    have stored := (reset _ _ _ current).store (p := v 13) handler args (by omega)
      (by omega) (.inr rfl) 0
    exact ⟨_, _, stored, answer, read_store _ _ _ _ (by decide)⟩
  rename_i nonempty
  rw [if_neg nonempty] at answer
  have paid := current.debit (cost := VM.units (v 14)) handler args (by omega)
  obtain ⟨n, w, live, next⟩ := answer
  exact ⟨_, w, n, reset _ _ _ paid, live, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
