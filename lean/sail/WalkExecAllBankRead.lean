import WalkExecAllBankAged
import WalkExecAllBankWrite
import WalkExecAllBankDebit
import WalkExecAllBankReturn
import WalkExecAllPushEntry
import ExecBankReadLength
import ExecBankReadFinish

/-! Read a resolved age from the live descriptor. Check the bound
  before reversing the index, then pass the charged span to the writer. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}
open BankSemantics

variable {start helper : Nat} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.bankRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.Read.Code (loadLinked e.text 0) start helper)
    (store : BankOp.WriteCode (loadLinked e.text 0) start writer)
    (write : StepWriter e lengths storage writer) :
    BankAged e lengths storage start 0 effects defs := by
  intro k pos rest st m work calls cursor b v pc id bank age u s fuel ready caller dst found aged hit
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  have small := Nat.lt_of_lt_of_le inside ready.cells.rows.limit
  have := caller.sp
  have := aged.stack.top
  let probe := put v 12 (BankOp.base v+16)
  have scratch : e.v 2-writerDepth ≤ probe 12 ∧ probe 12+16 ≤ e.v 2 := by
    change e.v 2-writerDepth ≤ BankOp.base v+16 ∧ BankOp.base v+16+16 ≤ e.v 2
    omega
  have same := RangeWrites.refl e.v m
  have memory := ready.cells.banks same.store same (t := probe) caller.machine scratch
  obtain ⟨d, j, data⟩ := memory.cells id bank found
  obtain ⟨pool, table, arena⟩ := ready.cells.pushPool handler.space same
  have machine := ready.bankMachine handler caller
  obtain ⟨_, live, bankId, distance, here⟩ := code.invoke image hit aged small
  obtain ⟨_, checked, row, sel, ptr, count, next⟩ :=
    code.readCount image here live bankId distance machine memory.pointer pool inside data.data
  by_cases valid : age < bank.values.length
  case neg =>
    rw [if_pos (by omega)] at next
    have absent : BankStorage.peek bank.values age = none :=
      List.getElem?_eq_none (by simp only [List.length_reverse]; omega)
    simp only [indexed, found, Option.bind_some,
      absent, Option.bind_none]
    exact Link.ThroughMemory.done (ready.bankFailure handler caller (code.reject layout image next checked))
  rw [if_neg (by omega)] at next
  obtain ⟨_, fields, lookup⟩ := code.offsetsAt image next checked row sel ptr count pool
    table arena data.data.countBound valid
  let f := bank.values.length-1-age
  have good : f < bank.values.length := by unfold f; omega
  let xs := bank.values[f]
  have item : bank.values[f]? = some xs := List.getElem?_eq_getElem good
  have stored := data.values _ _ item
  obtain ⟨borrow, away, clear⟩ := stored.span
  let p := SourceOp.payloadPtr d lengths (SourceOp.slotPtr storage d (Deque.index j f d.capacity))
  have pointer : SourcePointer e m lengths storage st xs p :=
    ⟨MoveBanks.away (t := probe) ready.cells.banks caller.machine scratch found data item,
      .inr ⟨id, bank, _, d, j, found, item, data.data, rfl⟩⟩
  have value := code.find image lookup fields data.data good stored
  have fits := ready.cells.bounded bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? item)
  have result := code.finish layout store image value machine fits borrow away clear
  have budget := ready.state.budget.balance.symm.trans ready.words.remaining
  dsimp only at result
  rw [budget] at result
  have peek : BankStorage.peek bank.values age = some xs := by
    rw [BankStorage.peek, List.getElem?_reverse valid]
    exact item
  simp only [indexed, found, Option.bind_some,
    peek, pricedWrite, if_pos fits]
  let z := BankOp.span v m p xs.length
  have state : WriteState e lengths storage k pos rest st z work calls cursor :=
    ready.scratch entry handler.space handler.arena handler.origin fun _ outside =>
      BankOp.span.keep (by omega)
  have staged : SliceCaller e v pc b z := caller.keep fun _ saved => BankOp.span.keep (by omega)
  by_cases enough : VM.units xs.length ≤ st.remaining
  · rw [if_pos enough] at result ⊢
    obtain ⟨_, call⟩ := result
    have paid := state.bankDebit handler staged enough
    have meter : MeterWrites e.v (receipt v z (bodyCost work (VM.units xs.length))) z :=
      fun _ away => receipt_outside _ _ _ _ (by rw [caller.machine]; omega)
    exact paid.finishBank handler.control entry write (staged.keep (meter.spills entry))
      layout store call (pointer.writerSource ready.cells handler.rom) fits
  rw [if_neg enough] at result ⊢
  exact Link.ThroughMemory.done (state.bankFailure handler staged result)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
