import RegScript.ReleaseHashFields
import RegScript.CSource.Memory.Fields

namespace RegScript.CSource.HashFields
open ReleaseHashFields

/-- Reading a packed hash header from any live subrange consumes the
same bytes as the list decoder and preserves the reader bounds. -/
theorem read_bind {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    {f : (Nat × Nat) × Reader → Option α} {g : (Nat × Nat) × Bytes → Option α}
    (step : ∀ fields next, Reader.Live next memory sizeMax →
      f (fields,next) = g (fields,next.unread memory)) :
    (read (Reader.byte? memory) r >>= f) = (read byte (r.unread memory) >>= g) := by
  simp only [ReleaseHashFields.read,bind,StateT.bind,Option.bind_assoc]
  apply Reader.byte_bind live
  intro field next valid
  dsimp only
  split
  · exact step _ next valid
  simp only [bind,StateT.bind,Option.bind_assoc]
  apply Reader.byte_bind valid
  intro count last lastLive
  dsimp only
  unfold guard
  split
  · exact step _ last lastLive
  · rfl

/-- The packed scanner calls rs_take with a null span after decoding
the header. Retain the consumed operand bytes for later execution. -/
def scan (memory : Bytes) (r : Reader) : Option Wire.Frame := do
  let ((_,count),next) ← ReleaseHashFields.read (Reader.byte? memory) r
  let last ← Reader.take? count next
  return .op ((r.unread memory).take (headerSize count + count)) (last.unread memory)

private def finish (wire : Bytes) (p : (Nat × Nat) × Bytes) : Option Wire.Frame :=
  let n := p.1.2
  if n ≤ p.2.length then some (.op (wire.take (headerSize n + n)) (p.2.drop n)) else none

theorem scan_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax) :
    scan memory r = ReleaseHashFields.frame (r.unread memory) := by
  unfold scan ReleaseHashFields.frame
  refine Eq.trans (b := (ReleaseHashFields.read byte (r.unread memory) >>= finish (r.unread memory))) ?_ ?_
  · apply read_bind live
    rintro ⟨width,n⟩ next valid
    simp only [finish,Reader.take?,Reader.take_eq,Reader.unread_length valid]
    split <;> simp [Reader.unread_skip]
  · cases hit : ReleaseHashFields.read byte (r.unread memory) with
    | none => rfl
    | some pair =>
      obtain ⟨⟨width,n⟩,tail⟩ := pair
      obtain ⟨fits,rfl⟩ := consumed hit
      simp only [bind,Option.bind_some,finish,List.length_drop,List.drop_drop,
        Wire.fixed,Wire.span,List.length_take]
      split <;> rename_i bound
      · rw [if_pos (by omega)]
        rfl
      · rw [if_neg (by omega)]
        rfl

end RegScript.CSource.HashFields
