import WalkExecAllBaseSource

/-! A base handler can charge after resolving its operands. Preserve
  the advanced reader and account for the debit exactly once. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {ret : Nat} {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.charge
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (ready : WriteState e lengths storage k (pos+1+args.length) rest (dispatchState st) m
      (Batch.unitCost work) (calls+1) cursor)
    (read : ReadStep e.v m a)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b ret) (enough : cost ≤ (dispatchState st).remaining)
    (same : ∀ i, i < BaseOp.base t ∨ t 2 ≤ i →
      h i = receipt t m (bodyCost (Batch.unitCost work) cost) i) :
    WriteState e lengths storage k (pos+1+args.length) rest
        {dispatchState st with remaining := (dispatchState st).remaining-cost}
        h (bodyCost (Batch.unitCost work) cost) (calls+1) cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner := by
  have entry := handler.ctrl.entry
  let fee := bodyCost (Batch.unitCost work) cost
  have := abi.sp
  have := abi.machine
  have := entry.top
  have := entry.high
  have := entry.machine
  unfold BaseOp.base at same
  have debit : MeterWrites e.v (receipt t m fee) m :=
    fun i away => receipt_outside _ _ _ _ (by omega)
  have delta : ReadStep e.v h m := fun i area _ outside =>
    (same i (by omega)).trans (debit i outside)
  have all : ReadStep e.v h a := fun i area pos fee =>
    (delta i area pos fee).trans (read i area pos fee)
  refine ⟨paid.writeState (args := args) (rest := rest) entry handler.space handler.arena
    enough all ?_, (caller.keep (debit.spills entry)).keep (fun i live => same i (by omega))⟩
  apply readArgs (args := []) ready.state entry handler.origin handler.space delta
  · exact (ready.state.budget.receipt abi.machine fee).keep (fun i lo _ => same i (by omega))
  exact (read_same _ _ fun i lo hi =>
    (same i (by omega)).trans (debit.stack entry i (by omega))).trans
    ready.state.driver.current.position

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
