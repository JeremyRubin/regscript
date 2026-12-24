import RegScript.ReleaseDirectory
import RegScript.CSource.Memory.Input

namespace RegScript.CSource.DequeRoutines
open ReleaseDirectory

private def readByte (memory : Bytes) (r : Reader) : Option (Nat × Reader) := do
  let (b,t) ← Reader.byte? memory r
  return (b.toNat,t)

private theorem byte_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    {f : Nat × Reader → Option α} {g : Nat × Wire → Option α}
    (step : ∀ n next, Reader.Live next memory sizeMax → next.toSpan = r.toSpan →
      f (n,next) = g (n,next.wire memory)) :
    (readByte memory r >>= f) = (octet (r.wire memory) >>= g) := by
  have first := Reader.byte_spec live
  rw [readByte,Reader.wire]
  cases xs : r.unread memory with
  | nil =>
    rw [xs] at first
    cases got : Reader.byte? memory r <;> rw [got] at first <;> cases first
    rfl
  | cons b bs =>
    rw [xs] at first
    cases got : Reader.byte? memory r with
    | none => rw [got] at first; cases first
    | some pair =>
      obtain ⟨v,t⟩ := pair
      have span : t.toSpan = r.toSpan := by rw [Reader.byte_next got]; rfl
      rw [got] at first
      cases first with
      | some pair =>
        obtain ⟨rfl,valid,rfl⟩ := pair
        exact step _ t valid span

/-- C rejects the redundant extension bytes 0..14 in one comparison. -/
def readDescriptor (memory : Bytes) (r : Reader) : Option (Descriptor × Reader) := do
  let (field,r) ← Reader.word? memory r
  if field % 16 ≠ 15 then return (⟨field/16,field%16,0⟩,r)
  let (ext,r) ← readByte memory r
  guard (15 ≤ ext)
  if ext / 16 ≠ 15 then return (⟨field/16,ext%16,2^(ext/16) - 1⟩,r)
  let (lo,r) ← readByte memory r
  let (hi,r) ← readByte memory r
  let mask := lo + 256*hi
  guard (mask < 32768 ∧ (mask = 32767 ∨ mask &&& (mask+1) ≠ 0))
  return (⟨field/16,ext%16,mask⟩,r)

theorem descriptor_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    {f : Descriptor × Reader → Option α} {g : Descriptor × Wire → Option α}
    (step : ∀ e next, Reader.Live next memory sizeMax → next.toSpan = r.toSpan →
      f (e,next) = g (e,next.wire memory)) :
    (readDescriptor memory r >>= f) =
      (descriptor Header.readU32 octet (r.wire memory) >>= g) := by
  simp only [readDescriptor,descriptor,bind,Option.bind_assoc]
  apply Reader.word_bind live
  intro field r1 h1 s1
  dsimp only
  split
  · exact step _ _ h1 s1
  simp only [Option.bind_assoc]
  apply byte_bind h1
  intro ext r2 h2 s2
  have ok : (ext / 16 ≠ 0 ∨ ext % 16 = 15) ↔ 15 ≤ ext := by omega
  simp only [ok,guard]
  split
  · simp only [pure,Option.bind_some]
    split
    · exact step _ _ h2 (s2.trans s1)
    simp only [Option.bind_assoc]
    apply byte_bind h2
    intro lo r3 h3 s3
    apply byte_bind h3
    intro hi r4 h4 s4
    dsimp only
    split
    · exact step _ _ h4 (s4.trans (s3.trans (s2.trans s1)))
    · rfl
  · rfl

end RegScript.CSource.DequeRoutines
