import WalkExecAllTxGetEntry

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

theorem ExtensionEntry.txAccess
    (h : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+414) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (data : TransactionData e svc)
    (table : ∃ ptr, readLE a 8 (e.v 10+8) = ptr ∧ ServiceTable e svc a ptr)
    (input : Reader e.domain (entry u ext) (e.caller 11+e.activation.origin e.dir)
      (pos+(args++rest).length)) (sel : UInt8) :
    ∃ ptr data, (∀ index, operand (SourceOp.value st.registers st.banks k.ids.head?) (u 13) sel = some index →
      Access e.text e.domain svc.transaction (entry u ext) (e.caller 11+e.activation.origin e.dir)
        (pos+(args++rest).length) ptr data index m work) ∧
      ∀ xs, result svc.transaction (SourceOp.value st.registers st.banks k.ids.head?) (u 13) sel work = some xs →
        TransactionSpan e data xs ∧ xs.length ≤ 520 ∧ VM.units xs.length ≤ st.remaining := by
  obtain ⟨ptr,slots,clear⟩ := h.txTable handler table
  have regs := handler.ctrl.entry
  have := regs.top
  have := regs.high
  have := regs.machine
  have := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.sp
  have mac : entry u ext 10 = e.v 10 := h.state.trans h.machine
  have rd : entry u ext 11 = e.v 2+10088 := h.rd.trans h.reader
  have sp : entry u ext 2 = u 2 := rfl
  let tag := operand (SourceOp.value st.registers st.banks k.ids.head?) (u 13) sel
  let idx := tag.getD 0
  obtain ⟨src,storage,valid⟩ := data.storage h.ready.kept (u 13) idx mac
    (lo := entry u ext 2-112) (hi := entry u ext 2) (by omega) (by omega)
  have index_eq (i : Nat) (found : tag = some i) : i = idx := by unfold idx; rw [found]; rfl
  refine ⟨ptr,src,?_,?_⟩
  · intro i found
    rw [index_eq i found]
    have := h.ready.state.outside.2
    have bound : e.activation.origin e.dir + (pos+(args++rest).length) ≤ e.program.length :=
      h.ready.state.driver.bounds.2
    refine ⟨h.txMachine handler,input,by omega,by omega,slots,by omega,by omega,storage,?_⟩
    intro xs supplied
    obtain ⟨safe,empty⟩ := valid xs supplied
    by_cases nil : xs = []
    · rw [empty nil,nil,List.length_nil]; omega
    have length := List.length_pos_iff.mpr nil
    have := (safe src (by omega) (by omega)).1.stack
    by_cases below : src+xs.length ≤ e.v 2-execStackDepth
    · omega
    by_cases above : e.v 2+22576 ≤ src
    · omega
    have := (safe (e.v 2-execStackDepth) (by omega) (by omega)).1.stack
    omega
  intro xs ok
  obtain ⟨i,found,ans⟩ := Option.bind_eq_some_iff.mp ok
  rw [index_eq i found] at ans
  obtain ⟨ys,supplied,selected⟩ := Option.bind_eq_some_iff.mp ans
  unfold accept at selected
  split at selected
  · contradiction
  split at selected
  · cases selected
    have := h.ready.state.budget.balance.symm.trans h.ready.words.remaining
    exact ⟨(valid _ supplied).1,by omega,by omega⟩
  contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
