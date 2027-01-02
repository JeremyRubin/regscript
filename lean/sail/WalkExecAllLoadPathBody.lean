import WalkExecAllLoadPathReturn
import WalkExecAllServiceRun

/-! The entire LOADPATH branch from the selected extension entry to
  the ordinary continuation, including invalid selectors and missing
  paths, the transaction callback, metering and scratch replacement. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

theorem BaseHandler.loadPath {svc : Link.Services}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (code : ExtensionOp.LoadPath.Code (loadLinked e.text 0) ext sites.byte word)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (installed : InstalledServices e svc) (data : TransactionData e svc)
    (tag : b = 0xcf)
    (fields : Extensions.Opcode.loadPath.frame (b.toNat%16) (args++rest) = some (.op args rest))
    (entry : ExtensionEntry e lengths storage k (pos+1) (args++rest) b st s a m work calls cursor
      (ext+112) w t u) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage))
      (Extensions.services svc.txContext host) defs) s
      ((Extensions.services svc.txContext host).ordinary k.ids pos b args st)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  subst b
  obtain ⟨id, sel, rfl⟩ := loadPathFields fields
  rw [List.cons_append,List.cons_append,List.nil_append] at entry
  obtain ⟨v, a', read, raw⟩ := entry.pathId handler simple code
  obtain ⟨q, z, current, status, bank, value⟩ := read.pathIndex handler code resolve back raw
  obtain ⟨d, row, plan⟩ := current.pathPlan handler installed data id
  have balance := current.ready.state.budget.balance.symm.trans current.ready.words.remaining
  have agree := loadPathModel svc.transaction host k.ids pos id sel st work current.ready.cells balance row
  cases found : number st k.ids.head? sel with
  | none =>
    rw [found] at agree current status
    change (Extensions.services svc.txContext host).ordinary k.ids pos 0xcf [id,sel] st = none at agree
    rw [agree]
    obtain ⟨_, hit⟩ := current.hit
    exact ServiceRun.reject (handler.extensionReject layout current.caller current.frame
      status hit current.ready.kept)
  | some index =>
    rw [found] at agree current
    obtain ⟨_, _, valid⟩ := plan index.toNat
    obtain ⟨_, hit⟩ := current.hit
    have run := code.run handler.move.image hit current.frame current.state current.table bank
      (value _ found) valid
    refine Link.ThroughServices.map (Link.ThroughTransaction.services (h := svc) run) ?_
    intro after done
    have returned := handler.pathReturn layout current row valid agree done
    change (match (Extensions.services svc.txContext host).ordinary k.ids pos 0xcf [id,sel] st with
      | none => e.result none after
      | some x => e.live (invariant e (Cells e lengths storage)) k (pos+1+1+1) rest x after)
      at returned
    cases out : (Extensions.services svc.txContext host).ordinary k.ids pos 0xcf [id,sel] st <;>
      rw [out] at returned <;> exact returned

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
