import WalkExecAllLoadPathMemory
import WalkExecAllExtensionExit

/-! LOADPATH pays and replaces the bank only on success. For rejection
  the callback may have written the temporary descriptor but has not
  changed caller state. -/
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

open ExtensionOp.LoadPath

theorem BaseHandler.pathReturn {id : UInt8} {ptr index table : Nat} {back : Cpu}
    {out : Option State} {answer : Option Bytes} {d : ReleaseDirectory.Bank}
    {tx : Link.Transaction}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (entry : ExtensionEntry e lengths storage k pos rest b st s a m work calls cursor
      (ext+345) w t u)
    (row : id.toNat < st.banks.length → PathRow e st m id lengths storage d)
    (plan : Plan e.text e.domain tx t m work id index table (poolBase e.v)
      st.banks.length storage ptr d)
    (agree : PathAgreement st id d (tx.value 256 index) out answer)
    (done : Done e.text e.domain t (e.start+154) ext m work (poolBase e.v+24 * id.toNat)
      (storage+d.offset) ptr answer back) :
    match (generalizing := false) out with
    | none => e.result none back
    | some x => e.live (invariant e (Cells e lengths storage)) k pos rest x back := by
  obtain ⟨n, q, z, frame, status, hit, same⟩ := done
  have := entry.caller.inner.top.trans entry.caller.args.sp
  have := entry.frame.stack.top
  have := handler.space.room
  cases answer with
  | none =>
    change out = none at agree
    rw [agree]
    have saved : WalkSpills e.v z m := fun i live => same i (by unfold scratch; omega)
    have read : ReadStep e.v z m := fun i area _ _ => same i (by unfold scratch; omega)
    exact handler.extensionReject layout (entry.caller.keep saved) frame status hit
      (entry.ready.kept.store read.range.store)
  | some xs =>
    obtain ⟨bank, p, found, valid, selected, rfl, enough, result⟩ := agree
    rw [result]
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    have small := Nat.lt_of_lt_of_le inside entry.ready.cells.rows.limit
    have zero := (row inside).fixed entry.ready.cells valid.1
    have room := (row inside).room entry.ready.cells valid
    have span := plan.span inside valid
    have outside := span.meter _ selected
    unfold SourceOp.MeterClear at outside
    let paid := receipt t m (bodyCost work (VM.units p.siblings.flatten.length))
    have source : SourceOp.Borrow e.domain paid ptr p.siblings.flatten :=
      (span.span _ selected).keep (fun j lo hi => receipt_outside _ _ _ _ (by omega))
    obtain ⟨current, saved⟩ := handler.extensionCharged (h := paid) entry.ready entry.caller
      entry.machine enough entry.frame.stack.top (fun i _ => rfl)
    obtain ⟨changed, spills, head, len⟩ := BankMemory.path handler current.cells small zero valid
      room source (t := t) (z := z) (by omega) same
    obtain ⟨_, _, eq, data, decl⟩ := row inside
    rw [found] at eq
    cases eq
    have := entry.machine
    have := handler.ctrl.entry.top
    have := handler.ctrl.entry.machine
    have := handler.ctrl.entry.high
    have live := data.keep (a := paid) (fun i lo hi => receipt_outside _ _ _ _
      (by unfold poolBase at lo hi; omega))
    have now := current.bankEdit handler found decl live
      (BankIndices.path bank.values _ valid p) head len changed
    exact handler.extensionAccept layout (saved.keep spills) frame status hit now

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
