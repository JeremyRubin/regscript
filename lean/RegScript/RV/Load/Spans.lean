import RegScript.RV.Load.FourReuse
import RegScript.RV.Load.SingleFields

namespace RegScript.RVReadLiterals
open RV64 Zstd RestrictedC

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

/-- A stream's bytes, checked extent and reverse cursor in the
original compressed section. -/
structure Span (input : ByteArray) (off : Nat) (part : ByteArray × Nat) : Prop where
  bound : off+part.1.size ≤ input.size
  bytes : part.1 = input.extract off (off+part.1.size)
  marker : startBits part.1 = some part.2

structure Four.Spans (v : Four) (input : ByteArray) (count : Nat) : Prop where
  a : Span input 6 v.a
  b : Span input (6+v.a.1.size) v.b
  c : Span input (6+v.a.1.size+v.b.1.size) v.c
  d : Span input (6+v.a.1.size+v.b.1.size+v.c.1.size) v.d
  last : 3*zstdLiteralProgram.segment count < count ∨ v.d.2 = 0

private theorem span_of_read {input : ByteArray} {i : Jump} {off : Nat} {p : ByteArray × Nat}
    (ok : i.readPart input off = some p) : Span input off p := by
  obtain ⟨_, bound, bytes, marker⟩ := Jump.part_span ok
  exact ⟨bound, bytes, marker⟩

theorem Four.spans {v : Four} {input : ByteArray} {count : Nat}
    (ok : readFour input count = some v) : v.Spans input count := by
  simp only [readFour, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨_, _, a, ha, b, hb, c, hc, d, hd, rfl⟩ := ok
  let off := 6+a.1.size+b.1.size+c.1.size
  let tail := input.extract off input.size
  have fits : off ≤ input.size := (Jump.part_span hc).2.1
  have extent : off+tail.size = input.size := by
    unfold tail
    rw [ByteArray.size_extract, Nat.min_self]
    omega
  simp only [readEnd, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hd
  obtain ⟨bits, marker, _, endOk, rfl⟩ := hd
  refine ⟨span_of_read ha, span_of_read hb, span_of_read hc, ?_, ?_⟩
  · refine ⟨Nat.le_of_eq extent, ?_, marker⟩
    change tail = input.extract off (off+tail.size)
    rw [extent]
  · by_cases valid : 3*zstdLiteralProgram.segment count < count ∨ bits = 0
    · exact valid
    simp [guard, valid, failure] at endOk

end RegScript.RVReadLiterals
