import WalkExecAllPushBorrow
import WalkExecAllPushCells
import WalkExecAllWritePrepare

/-! Run the linked bank-zero writer on the current cells. The caller
  supplies input stability through a possible length-header update. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage pos cursor slots : Nat} {st : State} {k : Scope}
  {s : Cpu} {m : RAM} {u : Registers} {work : Work} {calls : UInt32}
  {push ptr pc : Nat} {xs rest : Bytes}

theorem WriteState.pushBank
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (address : e.addr = 0x1b078)
    (image : Link.Image e.text)
    (writerCode : PushOp.Code (loadLinked e.text 0) push)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (gap : e.workspace+workspaceSize slots e.width ≤ e.v 2-execStackDepth ∨ e.v 2+22576 ≤ e.workspace)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2+40 ≤ e.v 2)
    (stack : PushOp.Stack e.domain u pc)
    (call : PushOp.Args u pc (poolBase e.v) ptr xs.length 0 false)
    (hit : ∃ fuel, Link.AtPC e.text e.domain s fuel push u m)
    (borrow : ∀ {bank b first}, st.banks[0]? = some bank →
      (residentBanks e.dir.banks)[0]? = some b →
      PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first →
      PushOp.Permitted bank xs →
      let i := Deque.index first bank.values.length b.capacity
      let dest := SourceOp.slotPtr storage b i
      PushProtected e lengths i dest xs.length b →
      SourceOp.Borrow e.domain (PushOp.lengthRAM (PushOp.saved u m) b lengths i dest xs.length)
        ptr xs) :
    Link.ThroughMemory e.text e.domain
      (WriteOutcome e lengths storage k pos rest work calls cursor u pc m (pushHead st xs)) s := by
  have rows := ready.cells.rows
  obtain ⟨bank, banks, head⟩ : ∃ bank banks, st.banks = bank::banks := by
    cases h : st.banks with
    | nil => exact (rows.nonempty (by rw [h]; rfl)).elim
    | cons bank banks => exact ⟨bank, banks, rfl⟩
  have present : st.banks[0]? = some bank := by rw [head]; rfl
  obtain ⟨b, first, data, decl⟩ := rows.row 0 bank present
  change PushOp.Bank e.domain m (poolBase e.v) lengths storage bank b first at data
  obtain ⟨memory, table, base⟩ := ready.cells.pushPool space (RangeWrites.refl e.v m)
  have writable := fun (pass : PushOp.Permitted bank xs) =>
    bankGeometry (e := e) (xs := xs) (i := Deque.index first bank.values.length b.capacity)
      rows decl data ready.cells.backing arena apart gap
      (SourceOp.wrapped.small data.row.cursor (data.capacity ▸ pass.1)) (data.accepts.mp pass.2).1
  have sourceSpan := fun pass => borrow present decl data pass (writable pass).1
  obtain ⟨_, atWriter⟩ := hit
  have run := writerCode.run (xs := xs) image atWriter call stack memory (Nat.pos_of_ne_zero rows.nonempty)
    (by unfold poolBase; omega) table base data (fun accepted => by
      have pass : PushOp.Permitted bank xs := ⟨accepted.1.resolve_left (by decide), accepted.2⟩
      obtain ⟨safe, headerRoom, room, mapped⟩ := writable pass
      exact ⟨safe.target (u := u) (by omega) headerRoom room mapped, sourceSpan pass⟩)
  simp only [PushOp.Allowed, Bool.false_eq_true, false_or] at run
  simp only [pushHead, head]
  by_cases permitted : PushOp.Permitted bank xs
  · rw [if_pos permitted] at run
    rw [if_pos permitted]
    have free : bank.values.length < b.capacity := data.capacity ▸ permitted.1
    simp only [PushOp.committed, PushOp.commitRow, if_pos free] at run
    have safe := (writable permitted).1
    have changes := PushWrites.written (m := m) (p := ptr) (bank := bank) (first := first)
      (storage := storage) (xs := xs) entry space address (u := u) (by omega) safe
    have cells := ready.cells.pushed entry space arena head decl permitted
      (u := u) (by omega) data safe (sourceSpan permitted) changes
    apply Link.ThroughMemory.map run.memory
    intro back result
    exact ready.acceptPush sp result changes cells
  rw [if_neg permitted] at run
  rw [if_neg permitted]
  exact Link.ThroughMemory.done (ready.rejectPush sp run
    (fun _ away => PushOp.saved.keep stack.room away))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
