import WalkExecRegisterView

/-! The writer may change a mask word while leaving every other live
  register intact. Use the actual workspace stride when separating
  two ordinary payloads. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {l : Site} {b id arity : UInt8} {mask dirty index backPC reader take writePC cell : Nat}
  {calls : UInt32} {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
variable {len remaining cursors : Nat} {bs tail rest : List UInt8} {next : Work}
variable {value : List UInt8} {values : List (List UInt8)}

open ReleaseBatch
variable {file : Register → Bytes} {i j src : Nat} {flag : Bool}

/-- The argument loader and the opcode writer enter the same cell
    routine at different stack depths. Its spills must remain separate
    from the resident cells and below the shadow array. -/
structure CellArea (v t : Registers) (workspace width : Nat) : Prop where
  room : 64 ≤ t 2
  top : t 2 ≤ v 2
  away : workspace+(4080+15*width) ≤ CellWrite.base t ∨ v 2+22576 ≤ workspace

theorem Writer.cellArea (visit : Writer v w) (space : RegisterSpace domain v workspace width)
    (sp : t 2+176 = w 2) : CellArea v t workspace width := by
  have := visit.stack
  have := visit.low
  have := space.room
  have away := space.away
  unfold OutsideWrite at away
  exact ⟨by omega, by omega, by unfold CellWrite.base; omega⟩

theorem CellArea.maskEq (area : CellArea v t workspace width)
    (small : index < 15) (bound : n ≤ 520) (fits : ordinarySlot v m index → n ≤ width) :
    readLE (registerRAM v t m workspace width index p n) 2 (v 2+10056) =
      readLE m 2 (v 2+10056) := by
  have := area.top
  have away := area.away
  unfold CellWrite.base at away
  apply read_same
  intro k lo hi
  exact registerRAM.keep small bound fits area.room (.inr (by omega)) (by omega)
    (by omega) (by omega) (by omega)

private theorem stride (ne : i ≠ index) :
    width * i + width ≤ width * index ∨ width * index + width ≤ width * i := by
  rw [← Nat.mul_succ, ← Nat.mul_succ]
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact .inl (Nat.mul_le_mul_left width lt)
  exact .inr (Nat.mul_le_mul_left width gt)

private theorem keepByte (area : CellArea v t workspace width) (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot v m index → n ≤ width)
    (k : Nat) (loc : (v 2+10560 ≤ k ∧ k < v 2+18390) ∨
      (workspace+2016 ≤ k ∧ k < workspace+4080+15*width))
    (lengths : k < workspace+2016+2 * index ∨ workspace+2016+2 * index+2 ≤ k)
    (cells : k < workspace+4080+width * index ∨ workspace+4080+width * index+width ≤ k)
    (shadow : k < v 2+10560+2 * index ∨ v 2+10560+2 * index+2 ≤ k)
    (data : k < v 2+10590+520 * index ∨ v 2+10590+520 * index+520 ≤ k) :
    registerRAM v t m workspace width index p n k = m k := by
  have := area.room
  have := area.top
  have away := area.away
  unfold CellWrite.base at away
  have saved : CellWrite.saved t m k = m k :=
    CellWrite.saved.keep (by omega) (by unfold CellWrite.base; omega)
  unfold registerRAM
  split
  · rename_i ordinary
    have := fits ordinary
    rw [CellWrite.residentRAM.keep (by unfold CellWrite.residentPtr; omega) lengths, saved]
  rw [CellWrite.shadowRAM.keep (by unfold CellWrite.payload; omega) shadow
    (by unfold poolBase; omega), saved]

theorem SlotValue.other (slot : SlotValue v m workspace width i flag value)
    (area : CellArea v t workspace width) (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot v m index → n ≤ width) (valid : i < 15) (ne : i ≠ index) :
    SlotValue v (registerRAM v t m workspace width index p n) workspace width i flag value := by
  have separation := stride (width := width) ne
  have := CellWrite.residentBound (width := width) small
  have := CellWrite.residentBound (width := width) valid
  have away := area.away
  unfold CellWrite.base at away
  have := area.top
  have size := slot.fits
  cases flag <;> apply slot.keep <;> intro k lo hi <;>
    simp only [regLength, regBytes, CellWrite.payload, CellWrite.residentPtr,
      Bool.false_eq_true, ↓reduceIte] at lo hi size <;>
    exact keepByte area small bound fits k (by omega) (by omega) (by omega)
      (by omega) (by omega)

theorem CellArea.dirtyAfter (area : CellArea v t workspace width) (small : index < 15) (bound : n ≤ 520)
    (fits : ordinarySlot v m index → n ≤ width) :
    dirtyBit v (registerRAM v t m workspace width index p n) i =
      if ordinarySlot v m index then dirtyBit v m i else dirtyBit v m i || decide (i = index) := by
  have := area.room
  have := area.top
  have away := area.away
  unfold CellWrite.base at away
  unfold dirtyBit registerRAM
  split
  · rename_i ordinary
    congr 1
    apply read_same
    intro k lo hi
    have := fits ordinary
    have := CellWrite.residentBound (width := width) small
    rw [CellWrite.residentRAM.keep (by unfold CellWrite.residentPtr; omega) (by omega)]
    exact CellWrite.saved.keep (by omega) (.inr (by omega))
  have room : readLE m 2 (v 2+10058) < 2^16 := read_fits _ _ _
  simp only [CellWrite.shadowRAM]
  rw [show v 2+10058 = poolBase v+1874 from rfl] at room ⊢
  rw [CellWrite.mark.value room small,
    Nat.testBit_or, Nat.testBit_two_pow]
  simp [eq_comm]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
