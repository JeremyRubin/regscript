import WalkExecAllBankDebit
import WalkExecAllBankReturn
import WalkExecAllWritePrepare
import ExecBankEdit

/-! Both edit paths publish one span and charge it once. These two
  disjoint updates leave the bank backing and dispatch state intact. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {m a z : RAM} {lengths storage slots id first next i j p : Nat}
  {b c : ReleaseDirectory.Bank} {bank : ReleaseMachine.Bank} {banks : List ReleaseMachine.Bank}
  {change : Option (Nat × Bytes)} {values : List Bytes} {st : State} {xs : Bytes}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
variable {k : Scope} {pos cursor pc fuel start entry store ret fwd age reg : Nat}
  {s back : Cpu} {v u w : Registers} {rest : Bytes} {work : Work} {calls : UInt32}
  {op : UInt8} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {front : Bool} {len : Nat}

structure EditPaid (e : Main) (v u : Registers) (pc : Nat) (a : RAM)
    (id : Nat) (front : Bool) (age p len : Nat) : Prop extends BankOp.Frame e.domain v u pc a where
  pool : u 8 = poolBase e.v
  descriptor : u (BankOp.rowReg front) = poolBase e.v+24 * id
  offset : front = false → u 9 = age
  size : front = false → u 14 = len
  ptr : readLE a 8 (BankOp.base v+8) = p
  length : readLE a 8 (BankOp.base v+16) = len

theorem WriteState.editPay
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.EditCode (loadLinked e.text 0) start entry store)
    (caller : SliceCaller e v pc op m)
    (ptr : p < 2^64) (small : len ≤ 520)
    (current : BankOp.EditReady e.domain v w pc (BankOp.span v m p len)
      (poolBase e.v) (poolBase e.v+24 * id) front age len)
    (hit : Link.AtPC e.text e.domain s fuel (BankOp.feePC start front) w (BankOp.span v m p len)) :
    if VM.units len ≤ st.remaining then
      ∃ a u f, WriteState e lengths storage k pos rest {st with remaining := st.remaining-VM.units len}
          a (bodyCost work (VM.units len)) calls cursor ∧
        readLE a 2 (e.v 2+10058) = readLE m 2 (e.v 2+10058) ∧
        SliceCaller e v pc op a ∧ EditPaid e v u pc a id front age p len ∧
        Link.AtPC e.text e.domain s f (BankOp.feePC start front+9) u a
    else e.result none s := by
  have := current.stack.top
  have := caller.sp
  let z := BankOp.span v m p len
  have state : WriteState e lengths storage k pos rest st z work calls cursor :=
    ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin
      (fun i away => BankOp.span.keep (by omega))
  have outer : SliceCaller e v pc op z :=
    caller.keep (fun i area => BankOp.span.keep (by omega))
  have machine := state.bankMachine handler outer
  have debit := (code.fee front).run layout handler.move.image hit current.toFrame machine
    current.machine (by cases front <;> decide) current.size small
  have balance := state.state.budget.balance.symm.trans state.words.remaining
  rw [balance] at debit
  split
  · rename_i enough
    rw [if_pos enough] at debit
    obtain ⟨u,frame,held,sizeEq,step⟩ := debit
    let a := receipt v z (bodyCost work (VM.units len))
    have paid := state.bankDebit handler outer enough
    have := machine.above
    have := handler.ctrl.entry.top
    have := handler.ctrl.entry.high
    have := handler.ctrl.entry.machine
    have := caller.machine
    have after : SliceCaller e v pc op a :=
      outer.keep (fun i area => receipt_outside _ _ _ _ (by omega))
    obtain ⟨src,size⟩ := BankOp.span.fields (v := v) (m := m) ptr (show len < 2^64 by omega)
    have flags : readLE a 2 (e.v 2+10058) = readLE m 2 (e.v 2+10058) :=
      read_same _ _ fun i lo hi =>
        (receipt_outside _ _ _ _ (by omega)).trans (BankOp.span.keep (by omega))
    refine ⟨a,u,_,paid,flags,after,⟨frame,(held 8 rfl).trans current.deques,
      (held (BankOp.rowReg front) (by cases front <;> rfl)).trans current.descriptor,
      fun h => (held 9 rfl).trans (current.offset h),?_,?_,?_⟩,step⟩
    · intro replace
      subst front
      exact sizeEq.trans current.size
    · exact (read_same _ _ (fun i lo hi => receipt_outside _ _ _ i (by omega))).trans src
    exact (read_same _ _ (fun i lo hi => receipt_outside _ _ _ i (by omega))).trans size
  rename_i bad
  rw [if_neg bad] at debit
  exact state.bankFailure handler outer debit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
