import RegScript.RV.Load.JumpScan
import RegScript.RV.Load.Start
import RegScript.RV.Load.Count

namespace RegScript.RVReadLiterals.Jump
open RV64 Zstd
open RVCopyLiterals (PlainAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

def Rejected (s : Registers) (m : RAM) (k : Nat) (run : Trace × RAM) :=
  ∃ j t, k ≤ j ∧ run = (execute rv code j 127 t).drive m ∧ Kept s t

def writes (i : Jump) (m : RAM) (lit ptr bits : Nat) :=
  storeLE (storeLE m 8 (lit+i.field) ptr) 4 (lit+(i.field+8)) bits

def readPart (i : Jump) (input : ByteArray) (off : Nat) : Option (ByteArray × Nat) := do
  let n ← le input i.offset 2
  let part ← slice input off n
  return (part, ← startBits part)

def Installed (i : Jump) (s : Registers) (m : RAM) (k lit src ptr left : Nat)
    (run : Trace × RAM) (part : ByteArray) (bits : Nat) :=
  ∃ j t, k ≤ j ∧ run = (execute rv code j i.nextPC t).drive (i.writes m lit ptr bits) ∧
    Kept s t ∧ t 10 = s 10 ∧ t 11 = s 11 ∧ i.Next t lit src ptr part.size left

theorem offset_bound (i : Jump) : i.offset+2 ≤ 6 := by cases i <;> decide

theorem jump_word {input : ByteArray} {m : RAM} {src p : Nat}
    (data : PlainAt m src input 0 input.size) (bound : p+2 ≤ input.size) :
    rv.join (rv.left (readLE m 1 (src+(p+1))) 8) (readLE m 1 (src+p)) =
      little input p 2 := by
  have lo := last_read data p (by omega)
  have hi := last_read data (p+1) (by omega)
  rw [hi, lo, shift_join (input[p]'(by omega)).toNat_lt
    (by have := (input[p+1]'(by omega)).toNat_lt; omega)]
  simp only [little, byteAt, getElem?_pos input p (by omega), getElem?_pos input (p+1) (by omega),
    Option.getD_some]
  omega

theorem valid_marker {input : ByteArray} {m : RAM} {src off n : Nat}
    (data : PlainAt m src input 0 input.size) (fits : off+n ≤ input.size) (more : n ≠ 0) :
    let part := input.extract off (off+n)
    let z := readLE m 1 (src+off+(n-1))
    part.size = n ∧ z < 256 ∧
      startBits part = if z = 0 then none else some (8*(n-1)+z.log2) := by
  intro part z
  have size : part.size = n := by
    unfold part
    rw [ByteArray.size_extract, Nat.min_eq_left fits, Nat.add_sub_cancel_left]
  have last : z = (part[n-1]'(by omega)).toNat := by
    unfold z part
    rw [Nat.add_assoc, last_read data _ (by omega), ByteArray.getElem_extract]
  rw [last]
  refine ⟨size, UInt8.toNat_lt _, ?_⟩
  simp only [startBits, size, getElem?_pos part (n-1) (by omega)]
  by_cases zero : part[n-1]'(by omega) = 0
  · simp [zero, guard, failure]
  · have nz : (part[n-1]'(by omega)).toNat ≠ 0 := fun h => zero (UInt8.toNat_inj.mp h)
    simp [guard, zero, nz]

end RegScript.RVReadLiterals.Jump
