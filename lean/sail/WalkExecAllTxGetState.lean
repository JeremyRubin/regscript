import WalkExecAllTxGetAccess
import WalkExecAllExtensionExit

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

open ExtensionOp.TxGet

def TxStore (e : Main) (lengths storage : Nat) (k : Scope) (pos : Nat) (rest : Bytes)
    (b : UInt8) (st : State) (calls : UInt32) (cursor : Nat) (w t : Registers)
    (value : Option Bytes) (ok : Bool) (z : RAM) :=
  WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
  ok = (value.bind (writeValue st b)).isSome ∧
  match value.bind (writeValue st b) with
  | none => CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial z
  | some next => ∃ work, WriteState e lengths storage k pos rest next z work calls cursor

theorem ExtensionEntry.txFailure
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+430) w t u)
    (same : ExtensionOp.TxGet.Scope (entry u ext) z m) :
    TxStore e lengths storage k (pos+args.length) rest b st calls cursor w t none false z := by
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.sp
  have sp : entry u ext 2 = u 2 := rfl
  have rd : entry u ext 11 = e.v 2+10088 := h.rd.trans h.reader
  have read : ReadStep e.v z m := fun i area cursor _ => same i (by omega) (by omega)
  exact ⟨h.caller.keep (fun i live => same i (by omega) (by omega)),rfl,
    h.ready.kept.store read.range.store⟩

theorem ExtensionEntry.txState
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+430) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (same : ExtensionOp.TxGet.Scope (entry u ext) z m)
    (after : OperandReader (u 18) (e.caller 11+e.activation.origin e.dir)
      (pos+(args++rest).length) z rest) :
    WriteState e lengths storage k (pos+args.length) rest st z work calls cursor ∧
    WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner := by
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.sp
  have rd : entry u ext 11 = e.v 2+10088 := h.rd.trans h.reader
  have sp : entry u ext 2 = u 2 := rfl
  refine ⟨h.ready.extensionAdvance handler (fun i away cur => same i (by omega) (by omega)) ?_,
    h.caller.keep (fun i live => same i (by omega) (by omega))⟩
  have position := after.pos
  rw [h.rd,h.reader,List.length_append] at position
  rw [position]; omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
