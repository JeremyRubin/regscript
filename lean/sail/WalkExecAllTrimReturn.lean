import WalkExecAllTrimState

/-! A failed TRIM may have consumed a selector before rejecting. A
  successful TRIM returns with the complete operand range consumed
  and exactly one bank's front and count replaced. -/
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

theorem BaseHandler.trimReturn {id first cap count p : Nat} {v q : Registers}
    {out : Option State} {answer : Option (Nat × Nat)} {effects : ReleaseControl.Effects State}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (entry : ExtensionEntry e lengths storage k pos (args++rest) b st s a m work calls cursor
      (ext+394) w t u)
    (sp : v 2 = u 2) (rd : v 11 = t 11)
    (row : id < st.banks.length →
      ExtensionOp.Trim.Bank e.domain v (poolBase e.v+24 * id) first cap count m)
    (agree : TrimAgreement st id first cap out answer)
    (frame : ExtensionOp.Frame e.domain t q (e.start+144) z)
    (status : q 10 = answer.isSome.toNat)
    (hit : Link.AtPC e.text e.domain s fuel (ext+502) q z)
    (writes : ExtensionOp.Trim.Effect v p (pos+(args++rest).length) (poolBase e.v+24 * id)
      m z rest answer) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s out
      (e.live (invariant e (Cells e lengths storage)) k (pos+args.length) rest) := by
  have := entry.caller.inner.top.trans entry.caller.args.sp
  have := entry.frame.sp
  have := entry.frame.stack.top
  have := entry.reader
  have := handler.space.room
  cases answer with
  | none =>
    change out = none at agree
    rw [agree]
    have saved : WalkSpills e.v z m := fun i live => writes i (by omega) (by omega)
    have read : ReadStep e.v z m := fun i area rel _ => writes i (by omega) (by omega)
    exact Link.ThroughMemory.done (handler.extensionReject layout (entry.caller.keep saved)
      frame status hit (entry.ready.kept.store read.range.store))
  | some pair =>
    obtain ⟨next, size⟩ := pair
    obtain ⟨bank, values, found, rfl, plan, result⟩ := agree
    rw [result]
    obtain ⟨head, len, data, same⟩ := writes
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    have := entry.ready.cells.rows.limit
    have saved : WalkSpills e.v z m :=
      fun i live => same i (by omega) (by omega) (by unfold poolBase; omega)
    have posEq := data.pos
    rw [rd, entry.reader, List.length_append] at posEq
    have now := entry.ready.trimmed handler found (row inside) plan head len
      (by rw [show e.v 2+10104 = e.v 2+10088+16 from rfl, posEq]; omega)
      (fun i area rel other => same i (by omega) (by omega) other)
    exact Link.ThroughMemory.done (handler.extensionAccept layout (entry.caller.keep saved)
      frame status hit now)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
