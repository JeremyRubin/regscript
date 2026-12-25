import CellWriteResidentCode

/-! Byte layout of the workspace register lengths and payloads. The
  width bound is independent of the number of resident stack cells. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

def residentPtr (workspace width index : Nat) := workspace+4080+width * index

structure Resident (domain : Nat → Prop) (v : Registers) (m : RAM)
    (machine workspace width : Nat) : Prop where
  pointer : Field domain v m 8 machine workspace
  storage : Region domain v workspace (4080+15*width)
  size : readLE m 4 (workspace+4056) = width
  positive : 0 < width
  bound : width ≤ 520

theorem Resident.sizeField (h : Resident domain v m machine workspace width) :
    Field domain v m 4 (workspace+4056) width := by
  have := h.storage.room
  have := h.storage.outside
  exact ⟨by omega, fun k lo hi => h.storage.mapped k (by omega) (by omega), by omega, h.size⟩

theorem Resident.savedFields (h : Resident domain v m machine workspace width)
    (stack : Stack domain v pc) : Resident domain v (saved v m) machine workspace width :=
  {h with
    pointer := {h.pointer with value := h.pointer.savedWord stack}
    size := h.sizeField.savedWord stack}

theorem residentBound (small : index < 15) :
    width * index + width ≤ 15 * width := by
  rw [← Nat.mul_succ, Nat.mul_comm 15]
  exact Nat.mul_le_mul_left width small

theorem residentSlot (storage : Region domain v workspace (4080+15*width))
    (small : index < 15) (fits : n ≤ width) :
    Region domain v (residentPtr workspace width index) n := by
  have := residentBound (width := width) small
  have := storage.room
  have := storage.outside
  unfold residentPtr
  exact ⟨by omega, fun k lo hi => storage.mapped k (by omega) (by omega), by omega⟩

theorem lengthSlot (storage : Region domain v workspace (4080+15*width))
    (small : index < 15) : Region domain v (workspace+2016+2 * index) 2 := by
  have := storage.room
  have := storage.outside
  exact ⟨by omega, fun k lo hi => storage.mapped k (by omega) (by omega), by omega⟩

def residentRAM (m : RAM) (workspace width index p n : Nat) :=
  setLength (Link.moveBytes m (residentPtr workspace width index) p n) (workspace+2016) index n

theorem residentRAM.length (bound : n ≤ 520) :
    readLE (residentRAM m workspace width index p n) 2 (workspace+2016+2 * index) = n :=
  read_store _ _ _ _ (by omega)

theorem residentRAM.source (small : index < 15) (stack : Stack domain v pc)
    (source : n ≠ 0 → Region domain v p n) (i : Nat) (inside : i < n) :
    residentRAM (saved v m) workspace width index p n (residentPtr workspace width index + i) =
      m (p + i) := by
  have := (source (by omega)).outside
  unfold residentRAM setLength
  rw [store_outside _ _ _ _ _ (by unfold residentPtr; omega), Link.moveBytes.read _ inside]
  exact saved.keep stack.room (by omega)

theorem residentRAM.keep {k : Nat}
    (data : k < residentPtr workspace width index ∨ residentPtr workspace width index+n ≤ k)
    (slot : k < workspace+2016+2 * index ∨ workspace+2016+2 * index+2 ≤ k) :
    residentRAM m workspace width index p n k = m k := by
  unfold residentRAM setLength
  rw [store_outside _ _ _ _ _ slot]
  exact if_neg (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
