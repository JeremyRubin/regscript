import RegScript.CSource.Batch.Decode
import RegScript.CSource.Memory.Fields

namespace RegScript.CSource.BatchRead
open ReleaseBatch (Raw readRaw Arg readArg)
open BatchDecode (program program_eq)

/-- The encoded ordinal is inclusive. All metadata and the payload
are borrowed from the same bounded instruction reader. -/
def frame (routines : Nat) (memory : Bytes) (r : Reader) : Option (Raw × Reader) := do
  let (last,r) ← Reader.byte? memory r
  let (size,r) ← Reader.word? memory r
  guard (size ≠ 0)
  let (arities,r) ← Reader.payload r memory routines
  let (payload,r) ← Reader.payload r memory size
  return (⟨program.visits last.toNat,arities,payload⟩,r)

theorem frame_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (routines : Nat) {f : Raw × Reader → Option α} {g : Raw × Bytes → Option α}
    (step : ∀ raw next, Reader.Live next memory sizeMax → f (raw,next) = g (raw,next.unread memory)) :
    (frame routines memory r >>= f) = (readRaw routines (r.unread memory) >>= g) := by
  simp only [frame,bind,Option.bind_assoc]
  refine (Reader.byte_bind live (g := fun p => readRaw routines (p.1::p.2) >>= g) ?_).trans
    (by cases r.unread memory <;> rfl)
  intro last a ha
  simp only [readRaw,bind,Option.bind_assoc]
  apply Reader.u32_bind ha
  intro size b hb
  by_cases nonzero : size > 0
  · simp only [guard,nonzero,Nat.ne_of_gt nonzero,ne_eq,↓reduceIte,pure,Option.bind_some]
    apply Reader.payload_bind hb routines
    intro arities c hc
    dsimp only
    apply Reader.payload_bind hc size
    intro payload t ht
    rw [program_eq]
    exact step ⟨last.toNat+1,arities,payload⟩ t ht
  · simp [guard,Nat.eq_zero_of_not_pos nonzero,failure]

/-- Read the complete argument before any debit, bank peek or register
write. Only the literal branch consumes a payload span. -/
def argument (cursors : Nat) (memory : Bytes) (r : Reader) : Option (Arg × Reader) := do
  let (source,r) ← Reader.word? memory r
  let (n,r) ← Reader.word? memory r
  if source = 0 then
    guard (n ≤ RestrictedC.Verifier.Batch.valueBytes)
    let (value,r) ← Reader.payload r memory n
    return (.literal value,r)
  guard (source ≤ 2*cursors)
  return (.fromBank source n,r)

theorem argument_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (cursors : Nat) {f : Arg × Reader → Option α} {g : Arg × Bytes → Option α}
    (step : ∀ a next, Reader.Live next memory sizeMax → f (a,next) = g (a,next.unread memory)) :
    (argument cursors memory r >>= f) = (readArg cursors (r.unread memory) >>= g) := by
  simp only [argument,readArg,bind,Option.bind_assoc]
  apply Reader.u32_bind live
  intro source a ha
  dsimp only
  apply Reader.u32_bind ha
  intro n b hb
  by_cases literal : source = 0
  · simp only [literal,↓reduceIte,Option.bind_assoc,show RestrictedC.Verifier.Batch.valueBytes = 520 from rfl]
    by_cases fits : n ≤ 520
    · simp only [guard,fits,↓reduceIte,pure,Option.bind_some]
      apply Reader.payload_bind hb n
      intro payload t ht
      exact step (.literal payload) t ht
    · simp [guard,fits,failure]
  · by_cases valid : source ≤ 2*cursors
    · simp only [literal,↓reduceIte,guard,valid,pure,Option.bind_some]
      exact step (.fromBank source n) b hb
    · simp [literal,guard,valid,failure]

end RegScript.CSource.BatchRead
