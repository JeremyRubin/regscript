import RegScript.Nano.Encoding.Bytes
import RegScript.Common

/-! CompactSize decoding at a scanner cursor. The prefix selects a
fixed-width reader. Each field bit is wired from the selected input
bytes in little-endian order. Canonicality is a branch circuit on those
bits; a short field rejects before the cursor can advance. -/
namespace RegScript.NanoBase.Compact

private def above (bits : List (Fin n)) (minimum : Nat) : Body n :=
  match bits with
  | [] => if minimum = 0 then .skip else .reject
  | reg :: rest =>
    let half := 2^rest.length
    if minimum < half then .branch reg .skip (above rest minimum)
    else .branch reg (above rest (minimum-half)) .reject

private def number (s : Frame n) : List (Fin n) → Nat
  | [] => 0
  | reg :: rest => (s reg).toNat * 2^rest.length + number s rest

private theorem number_lt (s : Frame n) (bits : List (Fin n)) :
    number s bits < 2^bits.length := by
  induction bits with
  | nil => simp [number]
  | cons reg rest ih =>
    cases b : s reg <;> simp [number, b, Nat.pow_succ] <;> omega

private theorem above_eq (bits : List (Fin n)) (s : Frame n) (minimum : Nat) :
    run (above bits minimum) s = if minimum ≤ number s bits then some s else none := by
  induction bits generalizing minimum with
  | nil => by_cases z : minimum = 0 <;> simp [above, number, run, z]
  | cons reg rest ih =>
    have bound := number_lt s rest
    by_cases small : minimum < 2^rest.length <;> cases b : s reg <;>
      simp [above, small, run, b, number, ih] <;> try omega
    split <;> split <;> first | rfl | omega

private def registers {n : Nat} : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k+1, h => ⟨k, by omega⟩ :: registers k (by omega)

private theorem registers_length (h : k ≤ n) : (registers k h).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [registers, ih]

private theorem read_number (v : Nat) (h : k ≤ n) :
    number (fun i : Fin n => v.testBit i.val) (registers k h) = v % 2^k := by
  induction k with
  | zero => simp [registers, number, Nat.mod_one]
  | succ k ih =>
    rw [registers, number, registers_length, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v/2^k) with even | odd
    · simp [even]
    · simp [odd, Nat.add_comm]

private theorem little_lt (field : List UInt8) : VM.littleEndian field < 2^(8*field.length) := by
  induction field with
  | nil => decide
  | cons b bs ih =>
    have bound := b.toNat_lt
    change b.toNat + 256*VM.littleEndian bs < 2^(8*(bs.length+1))
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    change _ < 2^(8*bs.length) * 256
    omega

private def fieldBit : List UInt8 → Nat → Bool
  | [], _ => false
  | b::bs, i => if i < 8 then b.toNat.testBit i else fieldBit bs (i-8)

private theorem fieldBit_eq (field : List UInt8) (i : Nat) :
    fieldBit field i = (VM.littleEndian field).testBit i := by
  induction field generalizing i with
  | nil => simp [fieldBit, VM.littleEndian]
  | cons b bs ih =>
    change _ = (b.toNat + 2^8 * VM.littleEndian bs).testBit i
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (show b.toNat < 2^8 from b.toNat_lt)]
    simp [fieldBit, ih]

private def readField (width minimum : Nat) (tail : List UInt8) : Option (Nat × List UInt8) := do
  let field := tail.take width
  guard (field.length = width)
  let bits := registers (8*width) (Nat.le_refl _)
  let s ← run (above bits minimum) (fun i => fieldBit field i.val)
  return (number s bits, tail.drop width)

private theorem field_eq (width minimum : Nat) (tail : List UInt8) :
    readField width minimum tail = (do
      let field := tail.take width
      guard (field.length = width)
      let v := VM.littleEndian field
      guard (minimum ≤ v)
      return (v,tail.drop width)) := by
  by_cases enough : (tail.take width).length = width
  · have bounded := little_lt (tail.take width)
    rw [enough] at bounded
    simp only [readField, enough, guard, if_true, pure, bind, Option.bind_some, above_eq,
      fieldBit_eq, read_number, Nat.mod_eq_of_lt bounded]
    split <;> simp [failure, read_number, Nat.mod_eq_of_lt bounded]
  · simp only [readField, guard, enough, if_false, failure, bind, Option.bind_none]

private def extended (tag : UInt8) : Bool :=
  (run (above (registers 8 (Nat.le_refl 8)) 253) (fun i => tag.toNat.testBit i.val)).isSome

private theorem extended_eq (tag : UInt8) : extended tag = decide (253 ≤ tag) := by
  unfold extended
  rw [above_eq, read_number, Nat.mod_eq_of_lt (show tag.toNat < 2^8 from tag.toNat_lt)]
  change _ = decide (253 ≤ tag.toNat)
  split <;> simp_all

/-- The exposed suffix is the unconsumed cursor of the enclosing
operand span. The encoded tag and payload bits determine acceptance. -/
def read (wire : List UInt8) : Option (Nat × List UInt8) := do
  let tag :: tail := wire | none
  if !extended tag then return (tag.toNat, tail)
  if byteEq tag 253 then readField 2 253 tail
  else if byteEq tag 254 then readField 4 65536 tail
  else readField 8 4294967296 tail

theorem read_eq : read = VM.readCompact := by
  funext wire
  cases wire with
  | nil => rfl
  | cons tag tail =>
    by_cases short : tag < 253
    · simp [read, VM.readCompact, extended_eq, short, UInt8.not_le.mpr short]
    · by_cases t : tag = 253 <;> by_cases f : tag = 254 <;>
        simp [read, VM.readCompact, extended_eq, short, (show (253 : UInt8) ≤ tag from Nat.le_of_not_gt short),
          byteEq_eq, field_eq, t, f]

end RegScript.NanoBase.Compact
