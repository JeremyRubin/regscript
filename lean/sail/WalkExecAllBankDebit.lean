import WalkExecAllSegmentDebit
import WalkExecAllSliceEntry

/-! A value charge affects the receipt while retaining the live bank and cursor views. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}

theorem WriteState.bankMachine
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m) :
    PolicyOp.VerifyMachine e.domain v m work := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have := caller.machine
  have := caller.sp
  have budget := ready.state.budget
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [caller.machine]; exact budget.spent, by rw [caller.machine]; exact budget.balance⟩
  rw [caller.machine, budget.pool]
  unfold poolBase
  omega

theorem WriteState.bankDebit
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m) (enough : cost ≤ st.remaining) :
    WriteState e lengths storage k pos rest {st with remaining := st.remaining-cost}
      (receipt v m (bodyCost work cost)) (bodyCost work cost) calls cursor := by
  have entry := handler.ctrl.entry
  have meter : MeterWrites e.v (receipt v m (bodyCost work cost)) m :=
    fun i away => receipt_outside _ _ _ _ (by rw [caller.machine]; omega)
  have read : ReadStep e.v (receipt v m (bodyCost work cost)) m :=
    fun i _ _ outside => meter i outside
  have budget := ready.state.budget.receipt caller.machine (bodyCost work cost)
  have balance := ready.words.remaining.symm.trans ready.state.budget.balance
  have words := ready.words.charged (ticks := 0) ready.bound balance enough ready.state.budget
    (by simpa using budget) (read.range.hash entry)
  refine ⟨?_, ready.frames.read entry read rfl, ready.root, ready.head,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining,
    Nat.le_trans (Nat.sub_le _ _) ready.bound, words, ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) ready.cells read.range enough⟩
  apply readArgs (args := []) ready.state entry handler.origin handler.space read budget
  exact (read_same _ _ fun i lo hi => meter.stack entry i (by omega)).trans
    ready.state.driver.current.position

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
