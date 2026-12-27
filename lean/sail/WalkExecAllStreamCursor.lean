import WalkExecAllStreamCursorState
import WalkExecAllCells
import WalkExecAllPushSlot

/-! Updating the hash counters, stream cursor, SIGHASH cache or active
  curve preserves every live bank and register slot across subsequent stores. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier

variable {e : Main} {v caller : Registers} {domain : Nat → Prop} {z m a : RAM}
  {pc slots lengths storage width workspace : Nat} {st : State} {file : Register → Bytes}

private theorem MachineUpdate.registers (same : MachineUpdate v z m)
    (entry : DequeCaller domain v caller pc)
    (arena : ArenaSpace domain v workspace slots width)
    (regs : CallRegisters v m workspace width file) :
    CallRegisters v z workspace width file := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have gap := arena.safe.2
  unfold workspaceSize at gap
  refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool,
    (read_same _ _ ?_).trans regs.fields.shadow, (read_same _ _ ?_).trans regs.fields.pointer,
    (read_same _ _ ?_).trans regs.fields.size⟩, regs.view.keep fun i region => same i (by omega)⟩
  all_goals exact fun i lo hi => same i (by omega)

/-- Commute the machine update past the writes permitted between
    bank reads. Restore the fields to invoke the original bank view. -/
private theorem MachineUpdate.commute (same : MachineUpdate v z m)
    (later : StoreWrites v workspace width a z) :
    ∃ r, StoreWrites v workspace width r m ∧ MachineUpdate v a r := by
  refine ⟨fun i => if (i < v 10+28 ∨ v 10+36 ≤ i) ∧ (i < v 10+56 ∨ v 10+64 ≤ i) ∧
    (i < v 10+88 ∨ v 10+344 ≤ i) then a i else m i, ?_, ?_⟩
  · intro i sp pos fee flags headers payload
    dsimp only
    split
    · exact (later i sp pos fee flags headers payload).trans (same i (by assumption))
    rfl
  exact fun i away => (if_pos away).symm

private theorem MachineUpdate.banks (same : MachineUpdate e.v z m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (data : Cells e lengths storage st m) :
    MoveBanks e.domain e.v z e.workspace e.width lengths storage st.banks := by
  intro _ stored _ t more machine scratch
  obtain ⟨r, writes, update⟩ := same.commute (more.store.trans stored)
  have rows := data.rows.stored entry arena writes
  have view := data.banks writes (RangeWrites.refl e.v r) machine scratch
  have := entry.top
  have := entry.machine
  have := entry.high
  refine ⟨(read_same _ _ ?_).trans view.pointer, view.room, view.mapped,
    (read_same _ _ ?_).trans view.count, view.bound,
    (read_same _ _ ?_).trans view.table, (read_same _ _ ?_).trans view.base, ?_⟩
  · exact fun i lo hi => update i (by omega)
  · exact fun i lo hi => update i (by unfold poolBase at lo hi; omega)
  · exact fun i lo hi => update i (by unfold poolBase at lo hi; omega)
  · exact fun i lo hi => update i (by unfold poolBase at lo hi; omega)
  intro id bank found
  obtain ⟨b, first, row, decl⟩ := rows.row id bank found
  obtain ⟨_, _, old⟩ := view.cells id bank found
  have := (List.getElem?_eq_some_iff.mp found).choose
  have := rows.limit
  refine ⟨b, first, (row.keep ?_).row, ?_⟩
  · intro i lo hi
    unfold poolBase at lo hi
    exact update i (by omega)
  intro j xs live
  have fits := data.fits bank (List.mem_of_getElem? found) xs (List.mem_of_getElem? live)
  rw [row.shape] at fits
  apply row.keepStored fits (row.values old live)
  intro i byte
  have valid := SourceOp.wrapped.small row.row.cursor
    (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp live).choose row.row.live)
  rcases byte with payload | ⟨side, lo, hi⟩
  · obtain ⟨low, high⟩ := (rows.placement decl).slot (storage := storage) valid
    have := data.backing.machine
    exact update i (by omega)
  obtain ⟨empty, ptr⟩ := rows.side side
  have cap : b.capacity = 1000 := by
    rw [empty] at decl
    cases id with
    | zero => cases decl; rfl
    | succ => contradiction
  have gap := arena.safe.2
  have := arena.headerSize
  exact update i (by omega)

theorem MachineUpdate.cells (same : MachineUpdate e.v z m)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (data : Cells e lengths storage st m) (suffix : Bytes) (curve : VM.Domain)
    (cache : CSource.Sighash.Cache) (hashCalls hashBlocks : Nat) :
    Cells e lengths storage {st with stream := suffix, curve, cache, hashCalls, hashBlocks} z := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have gap := arena.safe.2
  unfold workspaceSize at gap
  have := arena.headerSize
  have := data.cursors.small
  have := data.cursors.length
  exact ⟨same.registers entry arena data.regs,
    data.protected.trans (.keep (fun i region => same i (by omega))),
    same.banks entry arena data, data.clean, data.fits,
    data.rows.keep (fun i lo hi => same i (by omega)), data.backing,
    data.cursors.keep (fun i lo hi => same i (by omega)) (fun i lo hi => same i (by omega))⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
