import WalkExecAllTapResult
import WalkExecAllTapEntry
import WalkExecAllHashState
import WalkExecAllJoin
import WalkExecAllTrimState

/-! The hash loop only visits the consumed prefix. Its final cursor is
  the same front TRIM would publish, including a reset on exhaustion. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b id src sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {v w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {depth first p : Nat}

theorem WriteState.tapCommitted
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : TapCaller e w t v b m) (machine : t 10 = e.v 10)
    (found : st.banks[id.toNat]? = some bank)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id.toNat) lengths storage bank d first)
    (valid : depth ≤ bank.values.length) (enough : Compute.path 128 depth 0 ≤ st.remaining)
    (touch : BankTouch e.v id.toNat z (hashReceipt e.v (receipt e.v m
      (bodyCost work (Compute.path 128 depth 0))) depth (3*depth)))
    (head : readLE z 4 (poolBase e.v+24 * id.toNat+8) =
      (if depth = bank.values.length then 0 else Deque.index first depth d.capacity))
    (count : readLE z 4 (poolBase e.v+24 * id.toNat+12) = bank.values.length-depth) :
    WriteState e lengths storage k pos rest (tapCommitted st id bank depth)
      z (bodyCost work (Compute.path 128 depth 0)) calls cursor := by
  let paid := receipt e.v m (bodyCost work (Compute.path 128 depth 0))
  obtain ⟨state, _⟩ := handler.extensionCharged (h := paid) ready caller.caller machine
    enough caller.frame.stack.top (fun _ _ => by simp only [paid, receipt, machine])
  have recorded := state.hashed handler depth (3*depth)
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose
    ready.cells.rows.limit
  obtain ⟨layout, old, live, decl⟩ := ready.cells.rows.row id.toNat bank found
  have eq : old = first := live.row.start.symm.trans row.row.start
  have size : layout.capacity = d.capacity := live.capacity.symm.trans row.capacity
  subst old
  have plan := BankIndices.trim (front := depth) (back := 0)
    live.row.cursor live.row.live ⟨valid, Nat.zero_le _⟩
  have bound : bank.values.length - depth = 0 ↔ depth = bank.values.length := by omega
  have identity : (bank.values.drop depth).take (bank.values.length-depth) = bank.values.drop depth :=
    List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)
  simp only [Nat.sub_zero, ExtensionOp.Trim.keptStart, bound, identity] at plan
  rw [← size] at head
  have := handler.ctrl.entry.top
  have := handler.ctrl.entry.machine
  have := handler.ctrl.entry.high
  refine recorded.bankEdit handler found decl (live.keep ?_) plan head
    (by rw [List.length_drop]; exact count) (BankMemory.pop handler small touch)
  intro i lo hi
  unfold poolBase at lo hi
  exact (hashReceipt.outside _ _ _ _ i (by omega)).trans
    (receipt_outside _ _ _ _ (by omega))

theorem TapCaller.afterFold
    (caller : TapCaller e w t v b m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (inside : id.toNat < 64)
    (touch : BankTouch e.v id.toNat z (hashReceipt e.v (receipt e.v m
      (bodyCost work (Compute.path 128 depth 0))) depth (3*depth)))
    (same : ∀ i, v 2 ≤ i → i < e.v 2 → z i = m i) :
    TapCaller e w t v b z := by
  have := caller.frame.sp
  have := caller.frame.stack.top
  have := caller.caller.inner.top.trans caller.caller.args.sp
  have := handler.ctrl.entry.top
  have := handler.ctrl.entry.machine
  have := handler.ctrl.entry.high
  refine caller.keep ?_ (fun i lo hi => same i (by omega) (by omega))
  intro i area
  rcases area with lo | hi
  · exact same i (by omega) lo.2
  exact (touch i (by omega) (by unfold poolBase; omega)).trans
    ((hashReceipt.outside _ _ _ _ i (by omega)).trans (receipt_outside _ _ _ _ (by omega)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
