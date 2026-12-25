import WalkExecAllBankEditFinish

/-! BWRITE replaces one live value and retains the ring head and count. -/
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

theorem WriteState.replaceSlot
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.EditCode (loadLinked e.text 0) start entry store)
    (caller : SliceCaller e v pc op m) (found : st.banks[id]? = some bank)
    (paid : EditPaid e v w pc m id false age p xs.length)
    (hit : Link.AtPC e.text e.domain s fuel (start+352) w m)
    (valid : age < bank.values.length)
    (source : SourceOp.Borrow e.domain m p xs) (region : CellRegion e p xs) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (if bank.shape.accepts xs then some (BankSemantics.updated st id bank
        (bank.values.set (bank.values.length-1-age) xs)) else none)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  obtain ⟨b,first,row,decl⟩ := ready.cells.rows.row id bank found
  have := row.row.room
  obtain ⟨u,call⟩ := code.replace.callStore handler.move.image hit paid.toFrame paid.pool (by omega)
    paid.descriptor row.row (paid.offset rfl) valid paid.ptr (paid.size rfl)
  have := row.row.live
  have copy := ready.cells.copyBank handler apart code.storeCode caller found decl row row
    (fun _ _ => rfl) region source call (by omega) (fun r => r) (fun _ _ _ _ => rfl)
  split
  · rename_i accept
    rw [if_pos accept] at copy
    obtain ⟨a,same,memory,through⟩ := copy
    have plan := BankIndices.replace row.row.cursor row.row.live
      (i := bank.values.length-1-age) (by omega) xs
    have final := ready.bankEdit handler found decl row plan (same.head row)
      (by simpa using same.count row) memory
    apply Link.ThroughMemory.map through
    intro back result
    exact final.bankSuccess handler (caller.keep same.caller)
      (code.finish.replaceDone layout handler.move.image call result same.frame)
  rename_i bad
  rw [if_neg bad] at copy
  obtain ⟨a,same,touched,result⟩ := copy
  exact Link.ThroughMemory.done (same.reject handler ready caller found touched
    (code.finish.replaceDone layout handler.move.image call result same.frame))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
