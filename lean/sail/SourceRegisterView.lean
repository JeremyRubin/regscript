import SourceRegisterResident
import SourceRegisterShadow
import SourceBorrow
import WalkExecArgHeader

/-! Recover a register from the same live view used by the call
  argument writer. The output span is in the walker's scratch,
  disjoint from the shadow and register workspace. The end pointer
  must fit because the subsequent condition test computes it. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
open WalkBatch WalkBatch.Preflight ReleaseBatch
variable {caller : Registers} {back slots : Nat} {file : Register → Bytes} {flag : Bool}

theorem workspaceOf (fields : RegisterFields v m workspace width)
    (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller back) : Workspace domain m (v 10) workspace width := by
  have room := arena.room
  unfold workspaceSize at room
  have := entry.machine
  exact ⟨fun i lo hi => entry.mapped i (by omega) (by omega), fields.pointer, by omega,
    fun i lo hi => arena.mapped i lo (by unfold workspaceSize; omega), fields.size,
    arena.widthBound.1, arena.widthBound.2⟩

theorem registerBorrow (slot : SlotValue v m workspace width index flag bs)
    (small : index < 15) (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller back)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (scratch : t 12+16 ≤ v 2 ∧
      (t 12+16 ≤ workspace ∨ workspace+workspaceSize slots width ≤ t 12)) :
    let p := regBytes v workspace width index flag
    Borrow domain (output t p bs.length m) p bs ∧ MeterClear (v 10) p bs.length := by
  have := entry.top
  have := entry.low
  have := entry.high
  have := entry.room
  have := CellWrite.residentBound (width := width) small
  have fits := slot.fits
  unfold workspaceSize at scratch
  have apart := arena.safe.2
  have := entry.machine
  unfold workspaceSize at apart
  refine ⟨Borrow.stored ?_ ?_, ?_⟩
  · refine ⟨?_, ?_, slot.bytes⟩
    · cases flag <;> simp only [regBytes, CellWrite.payload, CellWrite.residentPtr,
        Bool.false_eq_true, ↓reduceIte] at fits ⊢ <;> omega
    intro i lo hi
    cases flag <;> simp only [regBytes, CellWrite.payload, CellWrite.residentPtr,
      Bool.false_eq_true, ↓reduceIte] at lo hi fits
    · exact arena.mapped i (by omega) (by unfold workspaceSize; omega)
    exact entry.stack i (by omega) (by omega)
  · cases flag <;> simp only [regBytes, CellWrite.payload, CellWrite.residentPtr,
      Bool.false_eq_true, ↓reduceIte] at fits ⊢ <;> omega
  unfold MeterClear
  cases flag <;> simp only [regBytes, CellWrite.payload, CellWrite.residentPtr,
    Bool.false_eq_true, ↓reduceIte] at fits ⊢ <;> omega

theorem RegisterCode.pointer (code : RegisterCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel source t m) (abi : Args t pc sel)
    (small : sel.toNat < 15) (entry : DequeCaller domain v caller back)
    (arena : ArenaSpace domain v workspace slots width) (regs : CallRegisters v m workspace width file)
    (machine : t 10 = v 10) (scratch : t 12+16 ≤ v 2 ∧
      (t 12+16 ≤ workspace ∨ workspace+workspaceSize slots width ≤ t 12))
    (endPtr : workspace+(4080+15*width) < 2^64) :
    let p := regBytes v workspace width sel.toNat (dirtyBit v m sel.toNat)
    let xs := file ⟨sel.toNat,small⟩
    Back text domain s t pc 1 (output t p xs.length m) ∧
      Borrow domain (output t p xs.length m) p xs ∧ MeterClear (t 10) p xs.length := by
  have first := common.first image hit abi
  rw [firstBlock, if_pos small] at first
  have := entry.machine
  have := entry.top
  have := entry.high
  have := entry.low
  have := entry.room
  have room : poolBase v+1876 ≤ 2^64 := by unfold poolBase; omega
  have pool : readLE m 8 (t 10+352) = poolBase v := by rw [machine]; exact regs.fields.pool
  have mask : readLE m 2 (poolBase v+1874) = readLE m 2 (v 2+10058) := rfl
  obtain ⟨_, w, fields, deque, next⟩ := code.select image first abi small
    (fun i lo hi => entry.mapped i (by omega) (by omega)) pool (by unfold poolBase; omega)
    room (fun i lo hi => entry.stack i (by unfold poolBase at lo; omega)
      (by unfold poolBase at hi; omega)) mask
  let r : Register := ⟨sel.toNat, small⟩
  have slot : SlotValue v m workspace width sel.toNat (dirtyBit v m sel.toNat) (file r) :=
    regs.view.live r
  obtain ⟨bytes, clear⟩ := registerBorrow slot small arena entry endPtr scratch
  rw [← machine] at clear
  refine ⟨?_, bytes, clear⟩
  unfold dirtyBit at slot ⊢
  cases flag : (readLE m 2 (v 2+10058)).testBit sel.toNat
  · rw [flag] at slot next
    have data := workspaceOf regs.fields arena entry
    rw [← machine] at data
    exact code.resident image next abi fields small data slot.length slot.fits
  rw [flag] at slot next
  exact code.modified common image next abi fields deque small room
    (fun i lo hi => entry.stack i (by unfold poolBase at lo; omega)
      (by unfold poolBase at hi; omega)) regs.fields.shadow (by omega)
    (fun i lo hi => entry.stack i (by omega) (by omega)) slot.length

theorem RegisterCode.read (code : RegisterCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel source t m) (abi : Args t pc sel)
    (small : sel.toNat < 15) (entry : DequeCaller domain v caller back)
    (arena : ArenaSpace domain v workspace slots width) (regs : CallRegisters v m workspace width file)
    (machine : t 10 = v 10) (scratch : t 12+16 ≤ v 2 ∧
      (t 12+16 ≤ workspace ∨ workspace+workspaceSize slots width ≤ t 12))
    (endPtr : workspace+(4080+15*width) < 2^64) :
    Reads text domain s t pc m (some (file ⟨sel.toNat, small⟩)) := by
  exact ⟨_, code.pointer common image hit abi small entry arena regs machine scratch endPtr⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
