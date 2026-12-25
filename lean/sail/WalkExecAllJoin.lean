import ExecJoin
import WalkExecAllBaseSource
import WalkExecAllDigitsFinish

/-! JOIN starts from the state after the selectors have run, including
  any stack pops. Concatenation debits the resulting budget and writes
  through the same register or deque paths as other base operations. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a m h : RAM} {lengths storage slots pos cursor cost : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {rest : Bytes} {parts : List Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

private theorem charged
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b) (enough : cost ≤ st.remaining)
    (top : BaseOp.base t+1648 = t 2)
    (same : BaseOp.Join.Outside t h (receipt t m (bodyCost work cost))) :
    WriteState e lengths storage k pos rest {st with remaining := st.remaining-cost}
      h (bodyCost work cost) calls cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner := by
  have entry := handler.ctrl.entry
  have := abi.sp
  have := abi.machine
  have := entry.top
  have := entry.high
  have := entry.machine
  unfold BaseOp.Join.Outside at same
  unfold BaseOp.base at same top
  have debit : MeterWrites e.v (receipt t m (bodyCost work cost)) m :=
    fun i away => receipt_outside _ _ _ _ (by omega)
  have read : ReadStep e.v h m := fun i area _ outside =>
    (same i (by omega)).trans (debit i outside)
  have budget := (ready.state.budget.receipt abi.machine (bodyCost work cost)).keep
    (a := h) (fun i lo _ => same i (by omega))
  have balance := ready.words.remaining.symm.trans ready.state.budget.balance
  have words := ready.words.charged (ticks := 0) ready.bound balance enough ready.state.budget
    (by simpa using budget) (read.range.hash entry)
  refine ⟨⟨?_, ready.frames.read entry read rfl, ready.root, ready.head,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining,
    Nat.le_trans (Nat.sub_le _ _) ready.bound, words, ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) ready.cells read.range enough⟩,
    (caller.keep (debit.spills entry)).keep (fun i live => same i (by omega))⟩
  apply readArgs (args := []) ready.state entry handler.origin handler.space read budget
  exact (read_same _ _ fun i lo hi =>
    (same i (by omega)).trans (debit.stack entry i (by omega))).trans
    ready.state.driver.current.position

theorem BaseHandler.joinFinish
    (code : BaseOp.Join.Code (loadLinked e.text 0) sites.base)
    (store : BaseOp.DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b) (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (call : BaseOp.ByteCaller e.domain t u (e.start+356) a)
    (result : Batch.CallResult e.text e.domain s u (sites.base+83) m true)
    (same : ∀ i, BaseOp.base t+1584 ≤ i → i < t 2 → m i = a i)
    (resolved : BaseOp.Join.Parts e.domain t m parts) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pricedWrite st b parts.flatten (VM.units parts.flatten.length))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have run := code.run handler.links.entry.toLayout store handler.move.image call result same
    mapped (handler.machine abi ready.state.budget) resolved
  have balance := ready.state.budget.balance.symm.trans ready.words.remaining
  rw [balance] at run
  unfold pricedWrite
  by_cases valid : parts.flatten.length ≤ 520 ∧ VM.units parts.flatten.length ≤ st.remaining
  · rw [if_pos valid.1, if_pos valid.2]
    rw [if_neg (show ¬(520 < parts.flatten.length ∨ st.remaining < VM.units parts.flatten.length)
      by omega)] at run
    apply Link.ThroughMemory.bind run
    rintro back ⟨_, _, outside, target⟩
    obtain ⟨current, saved⟩ := charged handler ready caller abi valid.2 call.stack.top outside
    exact current.finishBase handler.control handler.ctrl.entry handler.links write store saved abi
      (offset := 16) valid.1 (by omega) target
  rw [if_pos (show 520 < parts.flatten.length ∨ st.remaining < VM.units parts.flatten.length
    by omega)] at run
  have reject := ready.failBase (effects := effects) (defs := defs) handler.control handler.links caller run
  split
  · rename_i fits
    rw [if_neg (fun funded => valid ⟨fits, funded⟩)]
    exact reject
  exact reject

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
