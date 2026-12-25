import WalkExecAllBankPushRow
import WalkExecAllPushGeometry
import WalkExecAllSliceEntry
import WalkExecAllBankResident

/-! Protect the source register across length writes and restore the caller
  after either successful descriptor update. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v : Registers} {m : RAM} {k : Scope} {b : UInt8}
  {lengths storage slots pos cursor cost pc : Nat} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {work : Work} {calls : UInt32}
  {st : State} {rest : Bytes}
open SourceOp

variable {a z : RAM} {id start push first p i : Nat} {s back : Cpu} {u w : Registers}
  {bank : ReleaseMachine.Bank} {d : ReleaseDirectory.Bank} {xs : Bytes}
  {replace : Bool} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem Cells.pushSource
    (cells : Cells e lengths storage st m)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (found : st.banks[id]? = some bank)
    (decl : (residentBanks e.dir.banks)[id]? = some d)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank d first)
    (source : Borrow e.domain m p xs)
    (bounds : CellRegion e p xs)
    (sp : e.v 2-writerDepth+16 ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (pass : bank.shape.accepts xs = true) :
    let i := Deque.index first bank.values.length d.capacity
    let dest := slotPtr storage d i
    PushProtected e lengths i dest xs.length d ∧
    PushOp.Target e.domain u (poolBase e.v+24 * id) lengths i dest xs.length d ∧
    Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) d lengths i dest xs.length) p xs := by
  intro i dest
  have valid := Deque.index_lt row.row.cursor row.row.live
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose cells.rows.limit
  obtain ⟨safe, header, room, mapped⟩ := bankGeometry (e := e) (xs := xs)
    cells.rows decl row cells.backing handler.arena apart handler.gap valid (row.accepts.mp pass).1
  have := handler.space.room
  refine ⟨safe, ⟨header, room, mapped, ?_, ?_⟩, ?_⟩
  · intro j lo hi
    unfold PushOp.base at lo
    exact safe.stack j (by omega) (by omega)
  · intro j lo hi
    unfold poolBase at lo hi
    exact safe.stack j (by omega) (by omega)
  apply source.keep
  intro j lo hi
  have gap := handler.gap
  unfold workspaceSize at gap
  rcases bounds with resident | shadow
  · exact (PushOp.lengthRAM.keep (safe.regs j (.inr (.inr (by omega)))).1).trans
      (PushOp.saved.keep (by omega) (by unfold PushOp.base; omega))
  exact (PushOp.lengthRAM.keep (safe.stack j (by omega) (by omega)).1).trans
    (PushOp.saved.keep (by omega) (by unfold PushOp.base; omega))

theorem WriteState.pushedBank
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (found : st.banks[id]? = some bank)
    (decl : (residentBanks e.dir.banks)[id]? = some d)
    (row : PushOp.Bank e.domain m (poolBase e.v+24 * id) lengths storage bank d first)
    (pass : bank.shape.accepts xs = true)
    (sp : e.v 2-writerDepth+16 ≤ u 2 ∧ u 2+40 ≤ e.v 2) :
    let i := Deque.index first bank.values.length d.capacity
    let dest := slotPtr storage d i
    let a := PushOp.committed u m (poolBase e.v+24 * id) lengths storage p xs bank d first
    PushProtected e lengths i dest xs.length d →
    Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) d lengths i dest xs.length) p xs →
    WriteState e lengths storage k pos rest
      (BankSemantics.updated st id bank (pushedValues bank xs)) a work calls cursor ∧
      SliceCaller e v pc b a ∧ (∀ j, u 2 ≤ j → j < v 2 → a j = m j) := by
  intro i dest a safe source
  let copy := PushOp.copied (PushOp.saved u m) d lengths i dest p xs.length
  have small := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose ready.cells.rows.limit
  have := handler.space.room
  have kept (j : Nat) (lo : u 2 ≤ j) (hi : j < e.v 2+22576) :
      copy j = m j := (PushOp.copied.keep (safe.stack j (by omega) hi)).trans
        (PushOp.saved.keep (by omega) (.inr lo))
  have rows (j : Nat) (lo : poolBase e.v+24 * id ≤ j) (hi : j < poolBase e.v+24 * id+24) :
      copy j = m j := by
    unfold poolBase at lo hi
    exact kept j (by omega) (by omega)
  obtain ⟨_, plan, head, count⟩ := commitRowFields row rows xs
  have before : BankTouch e.v id (PushOp.saved u m) m :=
    fun _ region _ => PushOp.saved.keep (by omega) (by unfold PushOp.base; omega)
  have after : BankTouch e.v id a copy :=
    pushRowTouch e.v id first bank.values.length d.capacity copy
  have memory := BankMemory.store handler ready.cells found decl row
    (Deque.index_lt row.row.cursor row.row.live) (row.accepts.mp pass) safe before source after
  have same (j : Nat) (lo : u 2 ≤ j) (hi : j < e.v 2+22576)
      (away : j < e.v 2+8184 ∨ e.v 2+9720 ≤ j) : a j = m j := by
    apply Eq.trans _ (kept j lo hi)
    unfold a PushOp.committed PushOp.commitRow
    split <;> exact store_outside _ _ _ _ _ (by unfold poolBase; omega)
  have := caller.sp
  exact ⟨ready.bankEdit handler found decl row plan head count memory,
    caller.keep (fun j live => same j (by omega) (by omega) (by omega)),
    fun j lo hi => same j lo (by omega) (by omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
