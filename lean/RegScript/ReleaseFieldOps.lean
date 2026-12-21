import RegScript.CSourceCharge
import RegScript.CSource.Value.Digits
import RegScript.CSource.Value.JoinBits
import RegScript.CSource.Value.ReadProgram
import RegScript.CSource.Value.Slice
import RegScript.CSource.Value.Sum
import RegScript.CSource.Value.WriteProgram

namespace RegScript.CSource.ReleaseFieldOps
open VM BaseValue

def fixed (n width : Nat) : Option Bytes :=
  if 1 ≤ width ∧ width ≤ 8 ∧ n < 256^width then some (bigEndian n width) else none

theorem serialize_eq (x : UInt64) (w : UInt8) :
    WordStore.serialize x w = fixed x.toNat w.toNat := by
  rw [WordStore.serialize_eq, WordWrite.run_eq, fixed]

def sum (v : Bytes) (pivot w : UInt8) : Option Bytes :=
  WordStore.serialize (sumLoop v pivot).toUInt64 w

theorem sum_eq (v : Bytes) (pivot w : UInt8) (bound : v.length ≤ 64) :
    sum v pivot w = fixed (v.foldl (fun n x => n+(x.toNat-pivot.toNat)+(pivot.toNat-x.toNat)) 0) w.toNat := by
  simp [sum, serialize_eq, sumLoop_exact _ _ bound, absTotal, absTerm_correct, Nat.add_assoc]

def joined (a b : Bytes) (shift w : UInt8) : Option Bytes := do
  let v ← joinWord (← WordLoop.operand a) (← WordLoop.operand b) shift
  WordStore.serialize v w

def joinedSpec (a b : Bytes) (shift width : Nat) : Option Bytes := do
  guard (shift ≤ 64 ∧ unsigned b < 2^shift)
  fixed (unsigned a * 2^shift + unsigned b) width

theorem joined_eq (a b : Bytes) (shift w : UInt8) (ha : a.length ≤ 8) (hb : b.length ≤ 8) :
    joined a b shift w = joinedSpec a b shift.toNat w.toNat := by
  simp only [joined, WordLoop.operand_eq a ha, WordLoop.operand_eq b hb, bind, Option.bind_some]
  rw [joinWord_eq, readUint_eq _ ha, readUint_eq _ hb]
  let x := unsigned a * 2^shift.toNat + unsigned b
  by_cases sh : shift.toNat ≤ 64 <;> by_cases lo : unsigned b < 2^shift.toNat
  all_goals try (solve | simp [joinedSpec, sh, lo, guard, failure, Option.bind])
  simp only [sh, lo, true_and, joinedSpec, guard, and_self, ↓reduceIte, bind, pure, Option.bind_some, Nat.shiftLeft_eq]
  change ((if x < 2^64 then some x.toUInt64 else none).bind fun r => WordStore.serialize r w) = fixed x w.toNat
  by_cases fits : x < 2^64
  · rw [if_pos fits, Option.bind_some, serialize_eq, UInt64.toNat_ofNat_of_lt' fits]
  · rw [if_neg fits, Option.bind_none, fixed]
    split
    · have le := Nat.pow_le_pow_right (n := 256) (by decide) (show w.toNat ≤ 8 from by omega)
      omega
    · rfl

def sliceCharge (w : UInt8) : Nat :=
  Charge.spanUnits .word64 w.toNat ValueSlice.rules.chargeWidth

theorem sliceCharge_eq (w : UInt8) : sliceCharge w = units w.toNat := by
  rw [sliceCharge, ValueSlice.masks]
  exact Charge.spanUnits_eq .word64 _ (by have := w.toNat_lt; omega)

def slice (v : Bytes) (bytes : Bool) (start size width : Nat) : Bytes :=
  if bytes then byteOutput v start size width else bitOutput v start size width

theorem slice_eq (v : Bytes) (bytes : Bool) (start size width : Nat) :
    let unit := if bytes then 8 else 1
    (start+size)*unit ≤ 8*v.length → size*unit ≤ 8*width →
      slice v bytes start size width =
        bigEndian (field (unsigned v) (8*v.length) (start*unit) (size*unit)) width := by
  intro u within room
  cases bytes with
  | true =>
    change (start+size)*8 ≤ 8*v.length at within
    change size*8 ≤ 8*width at room
    simpa [slice, u, Nat.mul_comm 8] using byteOutput_eq v start size width (by omega) (by omega)
  | false =>
    change (start+size)*1 ≤ 8*v.length at within
    change size*1 ≤ 8*width at room
    simpa [slice, u] using bitOutput_eq v start size width (by omega) (by omega)

def digits (v : Bytes) (off : Nat) (width : UInt8) (n : Nat) : Bytes :=
  (List.range n).map (fun i => fieldAt v (off + i*width.toNat) width)

theorem digits_eq (v : Bytes) (off : Nat) (w : UInt8) (n : Nat)
    (one : 1 ≤ w.toNat) (eight : w.toNat ≤ 8) (allFit : off + w.toNat*n ≤ 8*v.length) :
    digits v off w n = (List.range n).map (fun i =>
      (field (unsigned v) (8*v.length) (off+i*w.toNat) w.toNat).toUInt8) := by
  apply List.map_congr_left
  intro i hi
  apply fieldAt_eq _ _ _ one eight
  have room := Nat.mul_le_mul_right w.toNat (show i+1 ≤ n from List.mem_range.mp hi)
  rw [Nat.succ_mul, Nat.mul_comm n] at room
  omega

end RegScript.CSource.ReleaseFieldOps
