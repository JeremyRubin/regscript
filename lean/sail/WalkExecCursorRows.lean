import WalkExecBankBacking
import WalkExecMoveSpace

/-! Execution binds cursor ages to initialized workspace rows, with
  one update per selected cursor and no change to the binding table. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {m a : RAM} {v caller : Registers}
  {workspace slots width pc origin size romSize addr cost storage p n : Nat}
  {program banks : Bytes} {ages bytes : List Nat} {dir : ReleaseControl.Directory}

/-- Bindings stay in the preflight table. Mutable ages occupy the
    four-byte rows at the start of the caller's workspace. -/
structure CursorRows (v : Registers) (m : RAM) (workspace : Nat)
    (banks : Bytes) (ages : List Nat) : Prop where
  small : banks.length ≤ 255
  count : readLE m 4 (v 2+9736) = banks.length
  pointer : readLE m 8 (v 2+9752) = workspace+16
  binding : ∀ i (h : i < banks.length), readLE m 1 (v 2+9776 + i) = banks[i].toNat
  length : ages.length = banks.length
  age : ∀ i (h : i < ages.length), readLE m 4 (workspace+16+4 * i) = ages[i]

theorem CursorRows.keep (rows : CursorRows v m workspace banks ages)
    (stack : ∀ k, v 2+9736 ≤ k → k < v 2+10031 → a k = m k)
    (table : ∀ k, workspace+16 ≤ k → k < workspace+16+4*ages.length → a k = m k) :
    CursorRows v a workspace banks ages := by
  have := rows.small
  refine ⟨rows.small, (read_same _ _ ?_).trans rows.count,
    (read_same _ _ ?_).trans rows.pointer, ?_, rows.length, ?_⟩
  · exact fun k lo hi => stack k lo (by omega)
  · exact fun k lo hi => stack k (by omega) (by omega)
  · exact fun i h => (read_same _ _ (fun k lo hi => stack k (by omega) (by omega))).trans
      (rows.binding i h)
  exact fun i h => (read_same _ _ (fun k lo hi => table k (by omega) (by omega))).trans
    (rows.age i h)

theorem CursorRows.stored (rows : CursorRows v m workspace banks ages)
    (entry : DequeCaller domain v caller pc)
    (space : MoveSpace domain v origin size romSize workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (writes : StoreWrites v workspace width a m) :
    CursorRows v a workspace banks ages := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.cells
  have := arena.safe.2
  have := arena.headerSize
  have := rows.length
  have := rows.small
  apply rows.keep
  all_goals
    exact fun k lo hi => writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem CursorRows.ageFits (rows : CursorRows v m workspace banks ages)
    (i : Nat) (inside : i < ages.length) : ages[i] < 2^32 := by
  rw [← rows.age i inside]
  exact read_fits _ _ _

theorem CursorRows.set (rows : CursorRows v m workspace banks ages)
    (arena : ArenaSpace domain v workspace slots width)
    (i : Nat) (inside : i < ages.length) (value : Nat) (fits : value < 2^32) :
    CursorRows v (storeLE m 4 (workspace+16+4 * i) value)
      workspace banks (ages.set i value) := by
  have := rows.length
  have := rows.small
  have := arena.headerSize
  have := arena.safe.1
  refine ⟨rows.small, (read_disjoint _ _ _ _ _ _ (by omega)).trans rows.count,
    (read_disjoint _ _ _ _ _ _ (by omega)).trans rows.pointer, ?_, by simpa using rows.length, ?_⟩
  · exact fun j h => (read_disjoint _ _ _ _ _ _ (by omega)).trans (rows.binding j h)
  intro j h
  rw [List.getElem_set]
  split
  · subst j
    exact read_store _ _ _ _ fits
  exact (read_disjoint _ _ _ _ _ _ (by omega)).trans (rows.age j (by simpa using h))

theorem firstRAM.cursorRows
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (space : ArenaSpace domain v workspace slots width) (small : dir.cursorBanks.length ≤ 255)
    (fits : storage < 2^64)
    (same : ∀ k, v 2+9736 ≤ k → k < v 2+10031 → a k = m k) :
    CursorRows v (firstRAM v a workspace dir.cursorBanks.length storage p n)
      workspace dir.cursorBanks (List.replicate dir.cursorBanks.length 0) := by
  have ptr := firstRAM.pointers (m := a) (p := p) (n := n) space small fits
  have := space.headerSize
  have := space.safe.1
  have fixed (k : Nat) (at_ : (v 2+9736 ≤ k ∧ k < v 2+9740) ∨
      (v 2+9776 ≤ k ∧ k < v 2+10031)) :
      firstRAM v a workspace dir.cursorBanks.length storage p n k = m k := by
    rw [firstRAM, execRAM.keep (by omega) (by omega),
      storageRAM.keep (by omega) (by omega) (by omega), same k (by omega) (by omega)]
  refine ⟨small, (read_same _ _ (fun k lo hi => fixed k (by omega))).trans data.cursors,
    ptr.ages, ?_, List.length_replicate, ?_⟩
  · exact fun i h => (read_same _ _ (fun k lo hi => fixed k (by omega))).trans (data.bank i h)
  intro i h
  rw [List.getElem_replicate]
  exact ptr.zero i (by simpa using h)

theorem firstRAM.residentCursorRows
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (small : dir.cursorBanks.length ≤ 255) (plan : backing dir slots width = .resident) :
    CursorRows v (firstRAM v (clearLengths m workspace) workspace dir.cursorBanks.length
      (residentBase workspace width) p n) workspace dir.cursorBanks
      (List.replicate dir.cursorBanks.length 0) := by
  have := storageBytes.positive parsed
  have := backing.fits plan
  have room := space.room
  unfold workspaceSize at room
  exact firstRAM.cursorRows data space small (by unfold residentBase; omega)
    fun k lo hi => clearLengths.stack space k (by omega) (by omega)

theorem firstRAM.allocatedCursorRows {contents : RAM} {zero : Bool}
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (space : ArenaSpace domain v workspace slots width) (small : dir.cursorBanks.length ≤ 255)
    (fresh : FreshSources domain v storage dir origin program.length addr bytes.length workspace slots width) :
    CursorRows v (firstRAM v
      (allocationRAM (clearLengths m workspace) zero storage (storageBytes dir) contents)
      workspace dir.cursorBanks.length storage p n) workspace dir.cursorBanks
      (List.replicate dir.cursorBanks.length 0) := by
  have := fresh.bound
  have := fresh.stack
  exact firstRAM.cursorRows data space small (by omega) fun k lo hi =>
    (allocationRAM.outside (by omega)).trans (clearLengths.stack space k (by omega) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
