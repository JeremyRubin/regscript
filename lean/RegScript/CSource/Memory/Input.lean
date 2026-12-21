import RegScript.CSource.Memory.UlebCursor

namespace RegScript.CSource.Reader

def start (memory : Bytes) : Reader := ⟨⟨some 0,memory.length⟩,0⟩

theorem start_live (memory : Bytes) : (start memory).Live memory memory.length := by
  constructor <;> simp [start]

theorem start_unread (memory : Bytes) : (start memory).unread memory = memory := by
  simp [start,unread]

/-- The wire parser uses bounded naturals for bytes. Only the proofs
observe the entire unread suffix between directory calls. -/
def wire (r : Reader) (memory : Bytes) := (r.unread memory).map UInt8.toFin

theorem start_wire (memory : Bytes) : (start memory).wire memory = memory.map UInt8.toFin := by
  rw [wire,start_unread]

/-- The caller abandons the reader if rs_uleb32 returns false. On success
retain the same physical span and the position reached by the last digit. -/
def word? (memory : Bytes) (r : Reader) : Option (Nat × Reader) := do
  let (next,some value) ← UlebCursor.run memory r | none
  return (value,next)

/-- A successful load can be followed by any operation that agrees on
live readers. On a failed load neither continuation runs. -/
theorem word_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    {f : Nat × Reader → Option α} {g : Nat × List Compute.Byte → Option α}
    (step : ∀ n next, Live next memory sizeMax → next.toSpan = r.toSpan →
      f (n,next) = g (n,next.wire memory)) :
    (word? memory r >>= f) = (Header.readU32 (r.wire memory) >>= g) := by
  obtain ⟨value,exec,valid,parsed⟩ := UlebCursor.run_eq live
  rw [word?,exec,wire,← parsed]
  cases value with
  | none => rfl
  | some n => exact step n _ valid rfl

end RegScript.CSource.Reader
