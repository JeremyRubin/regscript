import WalkExecAllBankAged
import WalkExecAllBankBranches
import WalkExecAllBankEditFront
import WalkExecAllBankEditReplace

/-! The public BWRITE and PUSHFRONT cases over arbitrary machine states.
  Invalid destinations fail before the charge. Invalid widths may fail
  afterwards. Neither speculative change escapes a failed execution. -/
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

private theorem storeEdit {ok : Prop} [Decidable ok] :
    BankSemantics.store st id bank xs
      (if ok ∧ bank.shape.accepts xs then some values else none) =
    if ok then
      if VM.units xs.length ≤ st.remaining then
        if bank.shape.accepts xs then
          some (BankSemantics.updated {st with remaining := st.remaining-VM.units xs.length}
            id bank values)
        else none
      else none
    else none := by
  by_cases check : ok
  · by_cases accept : bank.shape.accepts xs = true <;> simp [check, accept, BankSemantics.store]
  simp [check, BankSemantics.store]

private theorem editBounds
    (input : BankOp.EditSource e.domain v m (poolBase e.v) e.workspace e.width reg xs.length) :
    CellWrite.residentPtr e.workspace e.width reg < 2^64 ∧ xs.length ≤ 520 := by
  have := input.data.space
  have := input.data.positive
  have := input.data.bound
  have := input.fits
  have := CellWrite.residentBound (width := e.width) input.index
  unfold CellWrite.residentPtr
  omega

theorem BaseHandler.bankReplace
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.EditCode (loadLinked e.text 0) start entry store) :
    BankAged e lengths storage start 6 effects defs := by
  intro k pos rest st m work calls cursor op v pc id bank age u s fuel ready caller dst found live hit
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  obtain ⟨b,first,row,_⟩ := ready.cells.rows.row id bank found
  have input := ready.cells.editSource handler caller dst
  have read := code.read.replace layout code.cell handler.move.image hit live small row.row input
  simp only [BankSemantics.indexed, found, Option.bind_some, decide_true, ↓reduceIte, storeEdit]
  split
  · rename_i valid
    rw [if_pos valid] at read
    obtain ⟨_,_,current,step⟩ := read
    obtain ⟨ptr,size⟩ := editBounds input
    have debit := ready.editPay handler layout code caller ptr size current step
    split
    · rename_i enough
      rw [if_pos enough] at debit
      obtain ⟨a,w,n,paid,outer,active,call⟩ := debit
      obtain ⟨source,region⟩ := paid.cells.editBorrow (op := op) handler dst
      exact paid.replaceSlot handler apart layout code outer found active call valid source region
    rename_i short
    rw [if_neg short] at debit
    exact Link.ThroughMemory.done debit
  rename_i invalid
  rw [if_neg invalid] at read
  exact Link.ThroughMemory.done (ready.bankFailure handler caller read)

theorem BaseHandler.bankPushFront
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.EditCode (loadLinked e.text 0) start entry store) :
    BankPlain e lengths storage start 7 effects defs := by
  intro k pos rest st m work calls cursor op v pc id bank u s fuel ready caller dst found live hit
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  obtain ⟨b,first,row,_⟩ := ready.cells.rows.row id bank found
  have input := ready.cells.editSource handler caller dst
  have read := code.read.pushFront layout code.resident handler.move.image hit live small row.row input
  rw [← row.capacity] at read
  simp only [BankSemantics.body, storeEdit]
  split
  · rename_i free
    rw [if_pos free] at read
    obtain ⟨_,_,current,step⟩ := read
    obtain ⟨ptr,size⟩ := editBounds input
    have debit := ready.editPay handler layout code caller ptr size current step
    split
    · rename_i enough
      rw [if_pos enough] at debit
      obtain ⟨a,w,n,paid,outer,active,call⟩ := debit
      obtain ⟨source,region⟩ := paid.cells.editBorrow (op := op) handler dst
      exact paid.frontSlot handler apart layout code outer found active call free source region
    rename_i short
    rw [if_neg short] at debit
    exact Link.ThroughMemory.done debit
  rename_i full
  rw [if_neg full] at read
  exact Link.ThroughMemory.done (ready.bankFailure handler caller read)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
