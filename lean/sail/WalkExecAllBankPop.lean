import WalkExecAllBankPopRead
import WalkExecAllBankReturn
import WalkExecAllBankDebit
import WalkExecAllBankWrite
import ExecBankPopCharge

/-! POP and POPFRONT reject an empty bank before looking up a slot.
    With a live slot, the linked code updates the row before attempting
    the debit. Rejection after that point uses the edited memory. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {lengths storage slots policy take reader writer cell start op : Nat}
  {site : BatchId.Site} {sites : BaseSites}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem popBody (mode : op = 3 ∨ op = 4) (ord : Option Nat) (b : UInt8)
    (dst : b.toNat%16 < 15) (id : Nat) (st : State) (bank : ReleaseMachine.Bank) :
    body ord b op id none st dst bank = pop st b id bank (op = 4) := by
  rcases mode with rfl | rfl <;> rfl

theorem BaseHandler.bankPop
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.Pop.Code (loadLinked e.text 0) start)
    (store : BankOp.WriteCode (loadLinked e.text 0) start writer)
    (write : StepWriter e lengths storage writer)
    (mode : op = 3 ∨ op = 4) :
    BankPlain e lengths storage start op effects defs := by
  intro k pos rest st m work calls cursor b v pc id bank u s fuel ready caller dst found live hit
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  have small := Nat.lt_of_lt_of_le inside ready.cells.rows.limit
  obtain ⟨_, _, data, _⟩ := ready.cells.rows.row id bank found
  have := entry.top
  have := entry.fits 2
  have room : poolBase e.v+1592 ≤ 2^64 := by unfold poolBase; omega
  rw [show BankOp.arm op = 98 by rcases mode with rfl | rfl <;> rfl] at hit
  rw [popBody mode]
  have next := code.beginPop layout image hit live small room data.row
  by_cases empty : bank.values.length = 0
  · rw [if_pos empty] at next
    have reject : pop st b id bank (op = 4) = none := by
      simp [pop, BankStorage.pop, List.length_eq_zero_iff.mp empty]
    rw [reject]
    exact Link.ThroughMemory.done (ready.bankFailure handler caller next)
  rw [if_neg empty] at next
  obtain ⟨_, args, atSlot⟩ := next
  have valid : BankOp.Pop.logical op bank.values.length < bank.values.length := by
    unfold BankOp.Pop.logical
    split <;> omega
  let xs := bank.values[BankOp.Pop.logical op bank.values.length]
  have item : bank.values[BankOp.Pop.logical op bank.values.length]? = some xs :=
    List.getElem?_eq_getElem valid
  obtain ⟨_, _, z, _, current, staged, pointer, value, clear, state, atFee⟩ :=
    ready.bankPopRead handler code caller found mode args atSlot item
  have result := code.charge layout store image atFee state (current.bankMachine handler staged)
    value clear
  have fits := ready.cells.bounded bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? item)
  have budget := current.state.budget.balance.symm.trans current.words.remaining
  rw [budget] at result
  rw [popValue item, pricedWrite, if_pos fits]
  by_cases enough : VM.units xs.length ≤ (updated st id bank (removed op bank.values)).remaining
  · rw [if_pos enough] at result ⊢
    obtain ⟨_, call⟩ := result
    have paid := current.bankDebit handler staged enough
    have meter : MeterWrites e.v (receipt v z (bodyCost work (VM.units xs.length))) z :=
      fun _ away => receipt_outside _ _ _ _ (by rw [caller.machine]; omega)
    exact paid.finishBank handler.control entry write (staged.keep (meter.spills entry))
      layout store call (pointer.writerSource ready.cells handler.rom) fits
  rw [if_neg enough] at result ⊢
  exact Link.ThroughMemory.done (current.bankFailure handler staged result)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
