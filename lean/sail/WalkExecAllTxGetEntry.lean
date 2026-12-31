import WalkExecAllExtensionByte
import WalkExtendedSimple
import WalkExecAllTxGetModel
import WalkExecAllTransactionData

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

theorem ExtensionEntry.txField
    (h : ExtensionEntry e lengths storage k pos (field::rest) b st s a m work calls cursor
      (ext+154) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (known : field.toNat ≤ 12) :
    ∃ q z, ExtensionEntry e lengths storage k (pos+1) rest b st s a z work calls cursor
      (ext+414) w t q ∧ q 13 = field.toNat := by
  obtain ⟨r, c, current, slot⟩ := h.readField handler simple.tx (by decide)
  obtain ⟨n, hit⟩ := current.hit
  let q := put (put r 13 field.toNat) 10 12
  have next : Link.AtPC e.text e.domain s (n+3) (ext+400) q c := by
    have := current.frame.stack.top
    have := current.frame.stack.fits 2
    apply hit.then_segment handler.move.image (by decide)
    change Link.Reaches _ (runSegment _ rv 3 (ext+159) r) _ _
    rw [simple.txField, current.frame.sp,
      show rv.plus (ExtensionOp.base t) 1240 = ExtensionOp.base t+1240 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => current.frame.stack.mapped i (by omega) (by omega))
      slot ?_
    dsimp only
    rw [show put (put r 13 field.toNat) 10 (rv.plus 0 12) 10 = 12 from rfl,if_pos known]
    exact .tail _ _ _ _
  have mode := simple.txMode q
  rw [if_pos (show q 19 = 0 from current.execute)] at mode
  exact ⟨q,c,⟨current.ready,current.caller,current.before,current.machine,current.reader,current.dst,
    (current.frame.put 13 _ (by decide)).put 10 _ (by decide),current.state,current.dest,current.table,
    current.rd,current.execute,_,next.then_tail handler.move.image (by decide) mode⟩,rfl⟩

theorem ExtensionEntry.txTable
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+414) w t u)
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

theorem ExtensionEntry.txMachine
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+414) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell) :
    PolicyOp.VerifyMachine e.domain (ExtensionOp.TxGet.entry u ext) m work := by
  have entry := handler.ctrl.entry
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.sp
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have machine : ExtensionOp.TxGet.entry u ext 10 = e.v 10 := h.state.trans h.machine
  have sp : ExtensionOp.TxGet.entry u ext 2 = u 2 := rfl
  have budget := h.ready.state.budget
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [machine]; exact budget.spent, by rw [machine]; exact budget.balance⟩
  rw [machine, budget.pool]
  unfold poolBase
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
