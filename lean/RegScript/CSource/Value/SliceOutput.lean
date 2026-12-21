import RegScript.CSource.Value.SliceBuffer
import RegScript.ReleaseOrdinary

namespace RegScript.CSource.SliceBuffer
open VM BaseValue

set_option maxRecDepth 8192

/-- Do not form a source pointer for an empty copy. Otherwise require
both complete ranges, including the result offset after memset. -/
private def copy (v buf : Bytes) (offset pad length : Nat) : Option Bytes := do
  if length = 0 then return buf
  guard (0 < code.divisor)
  let src := offset / code.divisor
  guard (src + length ≤ v.length ∧ pad + length ≤ buf.length)
  return buf.take pad ++ (v.drop src).take length ++ buf.drop (pad + length)

private theorem copy_eq (v buf : Bytes) (start pad length : Nat)
    (fits : start + length ≤ v.length) (room : pad + length ≤ buf.length) :
    copy v buf (start*8) pad length =
      some (buf.take pad ++ (v.drop start).take length ++ buf.drop (pad+length)) := by
  have divisor : code.divisor = 8 := rfl
  by_cases empty : length = 0
  · simp [copy,empty]
  · simp [copy,empty,guard,divisor,fits,room]

private def clear (pad : Nat) (buf : Bytes) : Bytes :=
  List.replicate pad code.clear ++ buf.drop pad

private theorem cleared (buf : Bytes) {pad width : Nat} (room : pad ≤ width)
    (size : width ≤ buf.length) :
    (clear pad buf).length = buf.length ∧
    (clear pad buf).take pad = List.replicate pad (0 : UInt8) ∧
    (clear pad buf).drop width = buf.drop width := by
  have zero : code.clear = 0 := rfl
  refine ⟨by simp [clear]; omega,?_,?_⟩
  · simp [clear,zero]
  · rw [clear,List.drop_append,List.drop_eq_nil_of_le (by simpa using room),
      List.nil_append,List.length_replicate,List.drop_drop,Nat.add_sub_of_le room]

def fill (v buf : Bytes) (bytes : Bool) (start len width : Nat) : Option Bytes := do
  let step := if bytes then 8 else 1
  let bits := len * step
  let offset := start * step
  let count := Charge.spanUnits .word64 bits code.unit
  guard (count ≤ width ∧ width ≤ buf.length)
  let pad := width-count
  let cleared := clear pad buf
  if bytes then copy v cleared offset pad len
  else loop code.step v width pad offset bits cleared count

theorem fill_eq (v buf : Bytes) (bytes : Bool) (start len : Nat) (width : UInt8)
    (size : buf.length = 255)
    (fits : (start+len) * (if bytes then 8 else 1) ≤ 8*v.length)
    (room : len * (if bytes then 8 else 1) ≤ 8*width.toNat) :
    fill v buf bytes start len width.toNat =
      some (ReleaseFieldOps.slice v bytes start len width.toNat ++ buf.drop width.toNat) := by
  have unit : code.unit = 8 := rfl
  have capacity : width.toNat ≤ buf.length := by have := width.toNat_lt; omega
  let bits := len * (if bytes then 8 else 1)
  have n : bits ≤ 8*width.toNat := room
  have price := Charge.spanUnits_eq_bounded .word64 bits (by omega)
  have count : units bits ≤ width.toNat := by unfold units; omega
  obtain ⟨full,prefixEq,suffixEq⟩ := cleared buf (Nat.sub_le width.toNat (units bits)) capacity
  simp only [fill,unit,← show bits = len * (if bytes then 8 else 1) from rfl,price,guard,count,capacity,and_self,
    ↓reduceIte,bind,pure,Option.bind_some]
  cases bytes
  · have remaining : width.toNat - units bits + units bits = width.toNat := by omega
    simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_one] at fits ⊢
    have eq : bits = len := by simp [bits]
    rw [loop_eq _ _ _ _ _ _ _ rfl remaining (by omega) (by omega),prefixEq,suffixEq,eq]
    rfl
  · have eq : units bits = len := by simp [units,bits]; omega
    have remaining : width.toNat - units bits + len = width.toNat := by omega
    simp only [↓reduceIte] at fits ⊢
    rw [copy_eq _ _ _ _ _ (by omega) (by omega),remaining,prefixEq,suffixEq,eq]
    rfl

def valid (input : Nat) (bytes : Bool) (start len : Nat) (width : UInt8) : Prop :=
  let step := if bytes then 8 else 1
  width.toNat > 0 ∧ len * step ≤ 8*width.toNat ∧ (start+len) * step ≤ 8*input

instance (input : Nat) (bytes : Bool) (start len : Nat) (width : UInt8) :
    Decidable (valid input bytes start len width) := by unfold valid; infer_instance

def output (v buf : Bytes) (bytes : Bool) (start len : Nat) (width : UInt8) : Option Bytes := do
  guard (valid v.length bytes start len width)
  let written ← fill v buf bytes start len width.toNat
  return written.take width.toNat

private theorem length (v : Bytes) (bytes : Bool) (start len : Nat) (width : UInt8)
    (ok : valid v.length bytes start len width) :
    (ReleaseFieldOps.slice v bytes start len width.toNat).length = width.toNat := by
  rw [ReleaseFieldOps.slice_eq _ _ _ _ _ ok.2.2 ok.2.1]
  simp [VM.bigEndian]

theorem output_eq (v buf : Bytes) (bytes : Bool) (start len : Nat) (width : UInt8)
    (size : buf.length = 255) :
    output v buf bytes start len width =
      ReleaseMachine.sliceOut true v bytes start len width.toNat := by
  by_cases ok : valid v.length bytes start len width
  · have taken := List.take_append_length
      (l₁ := ReleaseFieldOps.slice v bytes start len width.toNat) (l₂ := buf.drop width.toNat)
    rw [length v bytes start len width ok] at taken
    simp only [output,guard,ok,↓reduceIte,fill_eq _ _ _ _ _ _ size ok.2.2 ok.2.1,
      bind,pure,Option.bind_some,taken]
    unfold valid at ok
    simp [ReleaseMachine.sliceOut,guard,← Nat.add_mul,ok.1,ok.2.1,ok.2.2]
  · unfold valid at ok
    simp [output,ReleaseMachine.sliceOut,valid,guard,← Nat.add_mul,ok]
    rfl

end RegScript.CSource.SliceBuffer
