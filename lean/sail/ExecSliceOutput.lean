import RegScript.CValueSlice
import Execution.Audit

/-! A scalar slice is left-padded with zero bytes. The bit loop emits
  its leading partial byte first, then whole bytes without changing
  the alignment of the source field. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open VM

def sliceOut (v : Bytes) (byteMode : Bool) (start len out : Nat) : Option Bytes := do
  let unit := if byteMode then 8 else 1
  let i := start * unit
  let bits := len * unit
  guard (out > 0 ∧ bits ≤ 8*out ∧ i+bits ≤ 8*v.length)
  return VM.bigEndian (VM.field (VM.unsigned v) (8*v.length) i bits) out

theorem sliceOut.length {v xs : Bytes} {mode : Bool} {start len out : Nat}
    (hit : sliceOut v mode start len out = some xs) : xs.length = out := by
  simp only [sliceOut, bind, Option.bind_eq_some_iff] at hit
  obtain ⟨_, _, value⟩ := hit
  cases value
  simp [VM.bigEndian]

def emit (data : Bytes) (off bits : Nat) : Nat → Bytes
  | 0 => []
  | k+1 =>
    let n := if bits%8 = 0 then 8 else bits%8
    (field (unsigned data) (8*data.length) off n).toUInt8 :: emit data (off+n) (bits-n) k

theorem emit_length (data : Bytes) (off bits count : Nat) :
    (emit data off bits count).length = count := by
  induction count generalizing off bits <;> simp [emit, *]

private theorem emit_byte (data : Bytes) (off bits k i : Nat)
    (count : k = units bits) (live : i < k) :
    (emit data off bits k)[i]'(by rw [emit_length]; exact live) =
      let shift := 8 * (k - 1 - i)
      let n := min 8 (bits - shift)
      (field (unsigned data) (8*data.length) (off+bits-shift-n) n).toUInt8 := by
  induction k generalizing off bits i with
  | zero => omega
  | succ k ih =>
    unfold units at count
    let n := if bits%8 = 0 then 8 else bits%8
    have first : bits = n+8*k ∧ 0 < n ∧ n ≤ 8 := by unfold n; split <;> omega
    cases i with
    | zero =>
      change (field (unsigned data) (8*data.length) off n).toUInt8 = _
      dsimp only
      rw [show min 8 (bits - 8*(k+1-1-0)) = n by omega,
        show off+bits-8*(k+1-1-0)-n = off by omega]
    | succ i =>
      change (emit data (off+n) (bits-n) k)[i]'(by rw [emit_length]; omega) = _
      rw [ih _ _ i (by unfold units; omega) (by omega)]
      dsimp only
      rw [show k + 1 - 1 - (i + 1) = k - 1 - i by omega, show off+n+(bits-n) = off+bits by omega,
        Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]

theorem bitOutput_eq (data : Bytes) (off bits width : Nat)
    (fits : off+bits ≤ 8*data.length) (room : bits ≤ 8*width) :
    bigEndian (field (unsigned data) (8*data.length) off bits) width =
      List.replicate (width-units bits) (0 : UInt8) ++ emit data off bits (units bits) := by
  have count : units bits ≤ width := by unfold units; omega
  apply List.ext_getElem
  · simp [bigEndian, emit_length]; omega
  intro i hi _
  have live : i < width := by simpa [bigEndian] using hi
  rw [slice_byte _ _ _ _ _ _ live fits]
  dsimp only
  by_cases pad : i < width-units bits
  · have zero : bits ≤ 8*(width - 1 - i) := by unfold units at pad; omega
    simp [zero, pad]
  have used : ¬bits ≤ 8*(width - 1 - i) := by unfold units at pad; omega
  simp only [List.getElem_append, List.length_replicate, pad, ↓reduceDIte, used, ↓reduceIte]
  rw [emit_byte _ _ _ _ _ rfl (by omega)]
  dsimp only
  rw [show units bits - 1 - (i - (width-units bits)) = width - 1 - i by omega]

theorem byteOutput_eq (data : Bytes) (start size width : Nat)
    (fits : start+size ≤ data.length) (room : size ≤ width) :
    bigEndian (field (unsigned data) (8*data.length) (start*8) (size*8)) width =
      List.replicate (width-size) (0 : UInt8) ++ (data.drop start).take size := by
  rw [Nat.mul_comm start, Nat.mul_comm size]
  apply List.ext_getElem
  · simp [bigEndian, Nat.min_eq_left (show size ≤ data.length-start by omega)]; omega
  intro i hi _
  have live : i < width := by simpa [bigEndian] using hi
  rw [slice_byte_mode _ _ _ _ _ _ live room (by omega)]
  by_cases pad : i < width-size
  · simp [pad]
  simp only [List.getElem_append, List.length_replicate, pad, ↓reduceDIte, ↓reduceIte,
    List.getElem_take, List.getElem_drop]
  let pos := start + (i - (width-size))
  have inside : pos < data.length := by unfold pos; omega
  have split : data.take pos ++ [data[pos]] ++ data.drop (pos+1) = data := by
    rw [List.take_append_getElem inside, List.take_append_drop]
  have byte := slice_aligned_byte (data.take pos) (data.drop (pos+1)) data[pos]
  rw [split, List.length_take, Nat.min_eq_left (Nat.le_of_lt inside)] at byte
  exact byte

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
