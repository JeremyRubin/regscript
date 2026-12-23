import RegScript.CSource.Batch.Decode
import RegScript.CSource.Memory.Fields

namespace RegScript.CSource.BatchRead
open ReleaseBatch (Arg readArg)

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
