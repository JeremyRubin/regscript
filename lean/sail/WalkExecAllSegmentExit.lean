import WalkExecAllSegmentCall
import WalkExecAllSegmentDebit

/-! Report the expanded count before testing the second segment fee.
  Success keeps the reported count readable across both meter stores.
  Failure restores the caller with the original balance. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Verifier CSource.Charge SegmentOp

variable {e : Main} {v w t : Registers} {s : Cpu} {m a : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {b : UInt8} {rest : Bytes}

theorem BaseHandler.segmentExit
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : SegmentOp.Layout (loadLinked e.text 0) start)
    (charge : ChargeCode (loadLinked e.text 0) start)
    (abi : BaseArgs e.v t e.start b) (args : SegmentCall e v t)
    (current : SegmentState e v lengths storage k pos rest st m a work calls cursor parts)
    (live : Live e.domain v w pc m (v 14) parts.length)
    (hit : Link.AtPC e.text e.domain s fuel (start+216) w m) :
    SegmentReturn e s v pc lengths storage k pos rest a calls cursor
      (if VM.units parts.length ≤ st.remaining then
        some (parts, {st with remaining := st.remaining-VM.units parts.length})
      else none) := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := args.machine
  have := handler.space.room
  have := abi.sp
  have := current.bound
  have buffer := args.buffer
  have dest := args.dest
  have sp := args.sp
  unfold BaseOp.base at buffer dest sp
  have below : v 13+8 ≤ v 10 := by omega
  have stored := current.store (p := v 13) handler args.toSegmentArgs
    (by omega) (by omega) (.inr (by omega)) parts.length
  have answer := charge.exit layout handler.move.image hit live.toFrame
    (current.machine handler args.toSegmentArgs) live.machine live.dest live.total
    current.bound (by omega) below
  have balance := current.ready.state.budget.balance.symm.trans current.ready.words.remaining
  dsimp only at answer
  rw [balance] at answer
  split
  · rename_i enough
    rw [if_neg (Nat.not_lt_of_le enough)] at answer
    refine ⟨_, _, stored.debit handler args.toSegmentArgs enough, answer, ?_⟩
    exact (read_same _ _ (fun i _ hi => receipt_outside _ _ _ i (by omega))).trans
      (read_store _ _ _ _ (by omega))
  rename_i short
  rw [if_pos (Nat.lt_of_not_le short)] at answer
  exact stored.failed answer

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
