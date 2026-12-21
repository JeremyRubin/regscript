import RegScript.RV.Load.JumpPart
import RegScript.RV.Load.Tail
import RegScript.RV.Copy.Request

namespace RegScript.RVReadLiterals
open RV64 Zstd Zstd.LiteralSource RestrictedC
open RVCopyLiterals (Lane PlainAt)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

/-- The fourth stream is present in the parser even when all the
symbols fit in the first three. Keep its marker until it is checked. -/
structure Four where
  a : ByteArray × Nat
  b : ByteArray × Nat
  c : ByteArray × Nat
  d : ByteArray × Nat

def readEnd (input : ByteArray) (count off : Nat) : Option (ByteArray × Nat) := do
  let tail := input.extract off input.size
  let bits ← startBits tail
  guard (3*zstdLiteralProgram.segment count < count ∨ bits = 0)
  return (tail, bits)

def readFour (input : ByteArray) (count : Nat) : Option Four := do
  guard (6 ≤ count)
  let a ← Jump.first.readPart input 6
  let b ← Jump.second.readPart input (6+a.1.size)
  let c ← Jump.third.readPart input (6+a.1.size+b.1.size)
  let d ← readEnd input count (6+a.1.size+b.1.size+c.1.size)
  return ⟨a, b, c, d⟩

theorem Jump.part_span {i : Jump} {input : ByteArray} {off : Nat} {a : ByteArray × Nat}
    (ok : i.readPart input off = some a) :
    le input i.offset 2 = some a.1.size ∧ off+a.1.size ≤ input.size ∧
    a.1 = input.extract off (off+a.1.size) ∧ startBits a.1 = some a.2 := by
  simp only [readPart, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨n, word, part, sliced, bits, marker, rfl⟩ := ok
  have fits : off+n ≤ input.size := by
    apply Classical.byContradiction
    intro h
    simp [slice, guard, failure, h] at sliced
  simp [slice, guard, fits] at sliced
  subst part
  simp only [ByteArray.size_extract, Nat.min_eq_left fits, Nat.add_sub_cancel_left]
  exact ⟨word, fits, trivial, marker⟩

theorem readFour_short {input : ByteArray} {count : Nat}
    (short : ¬(6 ≤ input.size ∧ 6 ≤ count)) : readFour input count = none := by
  by_cases enough : 6 ≤ count
  · have fail : Jump.first.readPart input 6 = none := by
      cases h : Jump.first.readPart input 6 with
      | none => rfl
      | some a => have := (Jump.part_span h).2.1; omega
    simp [readFour, guard, enough, fail]
  simp [readFour, guard, enough, failure]

def Four.lanes (f : Four) (src count : Nat) :=
  let w := zstdLiteralProgram.segment count
  let x := src+6
  let y := x+f.a.1.size
  let z := y+f.b.1.size
  [Lane.mk f.a.1 x f.a.2 w, Lane.mk f.b.1 y f.b.2 w,
    Lane.mk f.c.1 z f.c.2 w, Lane.mk f.d.1 (z+f.c.1.size) f.d.2 (count-3*w)]

end RegScript.RVReadLiterals
