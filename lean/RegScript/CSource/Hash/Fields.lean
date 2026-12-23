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

end RegScript.CSource.HashFields
