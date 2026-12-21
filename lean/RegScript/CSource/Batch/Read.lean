import RegScript.CSource.Batch.Decode
import RegScript.CSource.Memory.Fields

namespace RegScript.CSource.BatchRead
open ReleaseBatch (Raw readRaw Arg readArg)
open BatchDecode (program program_eq)
open RestrictedC.Verifier.Batch (batchRules)

/-- The encoded ordinal is inclusive. All metadata and the payload
are borrowed from the same bounded instruction reader. -/
def frame (routines : Nat) (memory : Bytes) (r : Reader) : Option (Raw × Reader) := do
  let (last,r) ← Reader.byte? memory r
  let (size,r) ← Reader.word? memory r
  guard (size ≠ 0)
  let (arities,r) ← Reader.payload r memory routines
  let (cursors,r) ← Reader.word? memory r
  guard (cursors ≤ program.maxCursors)
  let (ids,r) ← Reader.payload r memory cursors
  let (payload,r) ← Reader.payload r memory size
  return (⟨program.visits last.toNat,arities,ids,payload⟩,r)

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
    apply Reader.u32_bind hc
    intro cursors d hd
    rw [program_eq]
    by_cases valid : cursors ≤ 255
    · simp only [show batchRules.maxCursors = 255 from rfl,valid,↓reduceIte,Option.bind_some]
      apply Reader.payload_bind hd cursors
      intro ids e he
      dsimp only
      apply Reader.payload_bind he size
      intro payload t ht
      exact step ⟨last.toNat+1,arities,ids,payload⟩ t ht
    · simp [show batchRules.maxCursors = 255 from rfl,valid,failure]
  · simp [guard,Nat.eq_zero_of_not_pos nonzero,failure]

/-- Read the complete argument before any debit, bank peek or register
write. Only the literal branch consumes a payload span. -/
def argument (cursors : Nat) (memory : Bytes) (r : Reader) : Option (Arg × Reader) := do
  let (source,r) ← Reader.byte? memory r
  guard (source.toNat ≤ cursors)
  let (n,r) ← Reader.word? memory r
  if source = 0 then
    guard (n ≤ RestrictedC.Verifier.Batch.valueBytes)
    let (value,r) ← Reader.payload r memory n
    return (.literal value,r)
  return (.fromBank (source.toNat - program.firstCursor) n,r)

theorem argument_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    (cursors : Nat) {f : Arg × Reader → Option α} {g : Arg × Bytes → Option α}
    (step : ∀ a next, Reader.Live next memory sizeMax → f (a,next) = g (a,next.unread memory)) :
    (argument cursors memory r >>= f) = (readArg cursors (r.unread memory) >>= g) := by
  simp only [argument,bind,Option.bind_assoc]
  refine (Reader.byte_bind live (g := fun p => readArg cursors (p.1::p.2) >>= g) ?_).trans
    (by cases r.unread memory <;> rfl)
  intro source a ha
  by_cases ok : source.toNat ≤ cursors
  · simp only [readArg,bind,Option.bind_assoc,guard,ok,↓reduceIte,pure,Option.bind_some]
    apply Reader.u32_bind ha
    intro n b hb
    by_cases literal : source = 0
    · simp only [literal,↓reduceIte,Option.bind_assoc,show RestrictedC.Verifier.Batch.valueBytes = 520 from rfl]
      by_cases fits : n ≤ 520
      · simp only [fits,↓reduceIte,Option.bind_some]
        apply Reader.payload_bind hb n
        intro payload t ht
        exact step (.literal payload) t ht
      · simp [fits,failure]
    · simp only [literal,↓reduceIte,program_eq]
      exact step (.fromBank (source.toNat-1) n) b hb
  · simp [readArg,guard,ok,failure]

end RegScript.CSource.BatchRead
