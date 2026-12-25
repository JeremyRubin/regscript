import WalkExecAllPushStored
import WalkExecAllPushRows
import WalkExecAllPushProtected
import WalkExecBankBacking

/-! The payload lies inside the bank allocation. A separate length
  table, when present, lies between the register lengths and the
  workspace metadata. Neither region overlaps scratch or registers. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open SourceOp PushOp

variable {e : Main} {lengths storage slots id i n : Nat} {a m z : RAM}
  {u t : Registers} {b : ReleaseDirectory.Bank} {banks : List ReleaseMachine.Bank}

private theorem sideTable
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir banks)
    (decl : (residentBanks e.dir.banks)[id]? = some b) (side : lengths ≠ 0) :
    lengths = e.workspace+2046 ∧ b.capacity = 1000 := by
  obtain ⟨empty, ptr⟩ := rows.side side
  rw [empty] at decl
  cases id with
  | zero => cases decl; exact ⟨ptr, rfl⟩
  | succ => contradiction

theorem pushArea
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length
      e.addr e.bytes.length e.workspace e.width storage)
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir banks)
    (decl : (residentBanks e.dir.banks)[id]? = some b)
    (valid : i < b.capacity) (machine : t 10 = e.v 10)
    (scratch : e.v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ e.v 2) :
    SlotArea e.domain (t 10) (t 12) lengths storage i b := by
  obtain ⟨low, high⟩ := (rows.placement decl).slot (storage := storage) valid
  have := backing.bound
  have := backing.stack
  have := backing.machine
  refine ⟨by omega, fun k lo hi => backing.mapped k (by omega) (by omega), by omega, by omega, ?_⟩
  intro side
  obtain ⟨ptr, cap⟩ := sideTable rows decl side
  have := arena.fits
  have := arena.headerSize
  exact ⟨by omega, fun k lo hi => arena.mapped k (by omega) (by omega)⟩

/-- The only writes outside the new slot before the next source
    read are spills, the count, control data and ordinary registers. -/
theorem pushSlotKept
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (backing : BankBacking e.domain e.v e.owner e.dir (e.caller 11) e.program.length
      e.addr e.bytes.length e.workspace e.width storage)
    (sp : e.v 2-writerDepth ≤ u 2 ∧ u 2 ≤ e.v 2)
    (rows : PushRows e.domain e.v m e.workspace lengths storage e.dir banks)
    (decl : (residentBanks e.dir.banks)[id]? = some b)
    (valid : i < b.capacity)
    (writes : StoreWrites e.v e.workspace e.width a (increment z (poolBase e.v) n))
    (k : Nat) (byte : SlotByte b lengths storage i k) :
    a k = z k ∧ PushOp.saved u m k = m k := by
  have far : (k < e.v 2-execStackDepth ∨ e.v 2+22576 ≤ k) ∧
      (k < e.v 10 ∨ e.v 10+360 ≤ k) ∧
      (k < e.workspace+2016 ∨ e.workspace+2046 ≤ k) ∧
      (k < e.workspace+4080 ∨ e.workspace+4080+15*e.width ≤ k) := by
    rcases byte with payload | ⟨side, lo, hi⟩
    · obtain ⟨low, high⟩ := (rows.placement decl).slot (storage := storage) valid
      have := backing.stack
      have := backing.machine
      have := backing.workspace
      omega
    obtain ⟨ptr, cap⟩ := sideTable rows decl side
    have := space.cells
    have gap := arena.safe.2
    unfold workspaceSize at gap
    omega
  have := space.room
  rw [writes k (by omega) (by omega) (by omega) (by omega) far.2.2.1 far.2.2.2]
  exact ⟨store_outside _ _ _ _ _ (by unfold poolBase; omega),
    PushOp.saved.keep (by omega) (by unfold PushOp.base; omega)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
