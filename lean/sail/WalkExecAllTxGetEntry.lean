import WalkExecAllExtensionByte
import WalkExtendedTx
import WalkExecAllTxGetModel
import WalkExecAllTransactionData

namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}

theorem ExtensionEntry.txField {kind : UInt8}
    (h : ExtensionEntry e lengths storage k pos rest b st s a m work calls cursor
      (ext+46) w t u)
    (image : Link.Image e.text)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (tag : u 12 = kind.toNat) (known : (kind % 16).toNat ≤ 14) :
    ∃ q, ExtensionEntry e lengths storage k pos rest b st s a m work calls cursor
      (ext+81) w t q (q 20) ∧ q 20 = (kind % 16).toNat ∧
      rv.ltU (q 10) 7 = ExtensionOp.TxGet.indexFlag (q 20) := by
  obtain ⟨n, hit⟩ := h.hit
  let field := kind % 16
  let z := put (put u 20 field.toNat) 10 (rv.plus 0 15)
  have step := simple.txField rv u
  dsimp only at step
  rw [tag,Extended.txFieldMask] at step
  change runSegment _ _ _ _ _ = if field.toNat ≠ 15 then .tail (address (ext+77)) z
    else .tail (address (ext+49)) z at step
  rw [if_pos (show field.toNat ≠ 15 by unfold field; omega)] at step
  obtain ⟨delta,flag,mode⟩ := simple.txIndex rv z field rfl (ExtensionOp.TxGet.indexFlag_eq field)
  rw [if_pos (show z 19 = 0 from h.execute)] at mode
  let q := put z 10 delta
  have held : ExtensionOp.Frame e.domain t q (e.start+154) m := by
    unfold q z
    iterate 3 refine ExtensionOp.Frame.put ?_ _ _ (by decide)
    exact h.frame
  exact ⟨q,⟨h.ready,h.caller,h.before,h.machine,h.reader,h.dst,held,
    h.state,h.dest,rfl,h.rd,h.execute,_,
    (hit.then_tail image (by decide) step).then_tail image (by decide) mode⟩,rfl,flag⟩

theorem ExtensionEntry.txTable
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+81) w t u (u 20))
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (table : ∃ ptr, readLE a 8 (e.v 10+8) = ptr ∧ ServiceTable e svc a ptr) :
    ∃ ptr, ExtensionOp.Table e.text e.domain svc.transaction (u 8) ptr m ∧
      (ptr+88 ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ ptr) := by
  obtain ⟨ptr,header,slots⟩ := table
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.machine
  have := entry.high
  have current : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) a m := by
    intro i byte _
    have := byte.stack
    have := byte.machine
    exact h.before i (by omega) (by omega) (by omega)
  exact ⟨ptr,(slots.current current).transactionView
    ((read_same _ _ (fun i lo hi => h.before i (by omega) (by omega) (by omega))).trans header)
    (h.state.trans h.machine)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
