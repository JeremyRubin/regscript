import WalkExecAllTxGetRun

/-! A field that passed structural validation runs the linked TXGET
  handler. Its service boundary is the host callback, and the linked
  value writer performs the final register or bank update. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

theorem BaseHandler.txGet
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (route : ExtensionOp.TxGet.Route (loadLinked e.text 0) ext txget)
    (code : ExtensionOp.TxGet.Code (loadLinked e.text 0) txget word writer)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (write : StepWriter e lengths storage writer)
    (data : TransactionData e svc)
    (table : ∃ ptr, readLE a 8 (e.v 10+8) = ptr ∧ ServiceTable e svc a ptr)
    (family : b.toNat/16 = 11)
    (fields : Extensions.Opcode.txGet.frame (b.toNat%16) ((0x30::args)++rest) =
      some (.op (0x30::args) rest))
    (entry : ExtensionEntry e lengths storage k (pos+2) (args++rest) b st s a m work calls cursor
      (ext+154) w t u) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage))
        (Extensions.services svc.txContext host) defs) s
      ((Extensions.services svc.txContext host).ordinary k.ids pos b (0x30::args) st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+(0x30::args).length) rest) := by
  obtain ⟨field,sel,rfl,known⟩ := txFields fields
  rw [List.cons_append] at entry
  obtain ⟨q,c,current,raw,flag⟩ := entry.txField handler simple known
  have run := handler.txRun route code resolve back write data table current flag
    (sel := sel) (by rw [raw])
  rw [raw] at run
  have model := txModel svc.transaction host k.ids pos b field sel st work family known
    current.ready.cells.clean
    (current.ready.state.budget.balance.symm.trans current.ready.words.remaining)
  change (Extensions.services svc.txContext host).ordinary _ _ _ _ _ = _ at model
  rw [model,List.length_cons,List.length_cons,
    show ∀ n : Nat, pos+1+(n+1+1) = pos+2+1+n by omega]
  exact handler.txReturn layout run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
