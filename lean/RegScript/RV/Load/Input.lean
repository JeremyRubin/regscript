import RegScript.RV.Load.Layout
import RegScript.RV.Copy.Source

namespace RegScript.RVReadLiterals
open RV64 Zstd
open RVCopyLiterals (PlainAt)

theorem little_read {input : ByteArray} {m : RAM} {src : Nat}
    (data : ∀ i < input.size, input[i]? = some (m (src+i)))
    (off n : Nat) (fits : off+n ≤ input.size) :
    little input off n = readLE m n (src+off) := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [little, readLE, byteAt, data off (by omega), ih (off+1) (by omega), ← Nat.add_assoc]
    rfl

/-- The actual reader cursor backs every byte in the parser's suffix. -/
theorem suffix {input : ByteArray} {m : RAM} {src used : Nat}
    (data : ∀ i < input.size, input[i]? = some (m (src+i))) (fits : used ≤ input.size) :
    PlainAt m (src+used) (input.extract used input.size) 0 (input.size-used) := by
  constructor
  · simp [ByteArray.size_extract]
  intro j hj
  rw [Nat.zero_add, getElem?_pos _ _ (by rw [ByteArray.size_extract]; omega),
    ByteArray.getElem_extract, Nat.add_assoc, ← data _ (by omega), getElem?_pos _ _ (by omega)]

end RegScript.RVReadLiterals
