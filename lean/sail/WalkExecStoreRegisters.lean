import WalkExecStoreCell

/-! After a one-byte resident MOVE, every other register still
  reads its previous value, including any live shadow values. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier CSource.Charge ReleaseBatch

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {v w t u caller : Registers}
  {text bytes : List Nat} {pc site start addr policy workspace width slots owner count index src : Nat}
  {program bs : List UInt8} {b sel : UInt8} {file : Register → Bytes}
  {cur : Suspended} {fs : List Suspended} {work next : Work} {calls : UInt32}
  {origin size romSize k : Nat}

private theorem disjointCells {i j : Nat} (ordered : i < j) :
    width * i + width ≤ width * j := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left width ordered

theorem CellWrites.other {i : Nat} {flag : Bool} {value : Bytes}
    (same : CellWrites v workspace width index a m)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (space : MoveSpace domain v origin size romSize workspace width)
    (slot : SlotValue v m workspace width i flag value) (valid : i < 15) (other : i ≠ index) :
    SlotValue v a workspace width i flag value := by
  cases flag
  · have bound := CellWrite.residentBound (width := width) valid
    have gap := space.cells
    have := space.room
    have := arena.widthBound.1
    have fits : value.length ≤ width := slot.fits
    apply slot.keep
    · intro k lo hi
      simp only [regLength, Bool.false_eq_true, ↓reduceIte] at lo hi
      exact same k (by omega) (by omega) (by unfold CellWrite.residentPtr; omega)
    intro k lo hi
    simp only [regBytes, Bool.false_eq_true, ↓reduceIte, CellWrite.residentPtr] at lo hi
    apply same k (by omega) (by omega)
    unfold CellWrite.residentPtr
    rcases Nat.lt_or_gt_of_ne other with h | h <;>
      have := disjointCells (width := width) h <;> omega
  have fits : value.length ≤ 520 := slot.fits
  apply slot.keep
  · intro k lo hi
    simp only [regLength, ↓reduceIte] at lo hi
    exact same.stack small arena space (by omega) (by omega)
  intro k lo hi
  simp only [regBytes, ↓reduceIte, CellWrite.payload] at lo hi
  exact same.stack small arena space (by omega) (by omega)

theorem CellWrites.registers {x : UInt8}
    (same : CellWrites v workspace width index a m)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (space : MoveSpace domain v origin size romSize workspace width)
    (entry : DequeCaller domain v caller pc) (regs : CallRegisters v m workspace width file)
    (ordinary : ordinarySlot v m index)
    (length : readLE a 2 (workspace+2016+2 * index) = [x].length)
    (data : ∀ i b, [x][i]? = some b → a (CellWrite.residentPtr workspace width index + i) = b) :
    CallRegisters v a workspace width (fun r => if r.val = index then [x] else file r) := by
  have gap := space.cells
  have := space.room
  have stack := fun k => same.stack (k := k) small arena space
  have machine := fun k => same.machine (k := k) small arena entry
  have flags : readLE a 2 (v 2+10056) = readLE m 2 (v 2+10056) :=
    read_same _ _ fun k lo hi => stack k (by omega) (by omega)
  have dirty : readLE a 2 (v 2+10058) = readLE m 2 (v 2+10058) :=
    read_same _ _ fun k lo hi => stack k (by omega) (by omega)
  refine ⟨⟨(read_same _ _ ?_).trans regs.fields.pool,
    (read_same _ _ ?_).trans regs.fields.shadow, (read_same _ _ ?_).trans regs.fields.pointer,
    (read_same _ _ ?_).trans regs.fields.size⟩, ?_, ?_⟩
  · exact fun k lo hi => machine k (by omega) (by omega)
  · exact fun k lo hi => stack k (by omega) (by omega)
  · exact fun k lo hi => machine k (by omega) (by omega)
  · exact fun k lo hi => same.keep small arena.widthBound.1 (by omega) (by omega) (by omega)
  · intro r
    unfold ordinarySlot dirtyBit
    rw [flags, dirty]
    exact regs.view.clean r
  intro r
  rw [show dirtyBit v a r.val = dirtyBit v m r.val by unfold dirtyBit; rw [dirty]]
  split
  · rename_i hit
    subst index
    rw [regs.view.clean r ordinary]
    refine ⟨arena.widthBound.1, length, ?_⟩
    intro i b found
    simp [regBytes, readLE, data i b found]
  exact same.other small arena space (regs.view.live r) r.isLt (by assumption)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
