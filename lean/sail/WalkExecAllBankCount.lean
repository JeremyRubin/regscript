import WalkExecAllBankBranches
import WalkExecAllBankWrite
import WalkExecAllBaseSource
import ExecBankCount

/-! COUNT observes the live row and writes its eight-byte representation
  without a data movement fee. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots policy take reader writer cell start : Nat}
  {site : BatchId.Site} {sites : BaseSites}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.bankCount
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.CountCode (loadLinked e.text 0) start)
    (store : BankOp.WriteCode (loadLinked e.text 0) start writer)
    (write : StepWriter e lengths storage writer) :
    BankPlain e lengths storage start 5 effects defs := by
  intro k pos rest st m work calls cursor b v pc id bank u s fuel ready caller dst found live hit
  have rows := ready.cells.rows
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  have small := Nat.lt_of_lt_of_le inside rows.limit
  obtain ⟨decl, first, data, _⟩ := rows.row id bank found
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.fits 2
  have fits : poolBase e.v+1592 ≤ 2^64 := by unfold poolBase; omega
  obtain ⟨t, call⟩ := code.run store handler.move.image hit live small fits data.row
  have := caller.sp
  have := live.stack.top
  have := call.sp
  let a := BankOp.countWord (BankOp.base v) m bank.values.length
  have current : WriteState e lengths storage k pos rest st a work calls cursor :=
    ready.scratch entry handler.space handler.arena handler.origin fun i away => BankOp.countWord.keep (by omega)
  have held : WalkSpills e.v a m := fun i area => BankOp.countWord.keep (by omega)
  exact current.finishBank handler.control entry write (caller.keep held) layout store call
    (fun _ => .inl (by simp only [ReleaseWords.word, VM.bigEndian, List.length_map,
      List.length_reverse, List.length_range]; omega)) (by simp [ReleaseWords.word])

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
