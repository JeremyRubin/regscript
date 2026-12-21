import RegScript.ZstdLiterals
import RegScript.FourHNativeCopy

namespace RegScript.RVCopyLiterals
open FourHNative (Memory copyBytes)
open Zstd.LiteralSource (read)

/-- The raw source pointer denotes the unread span of the literal bytes. -/
def PlainAt (m : Memory) (src : Nat) (bytes : ByteArray) (offset n : Nat) : Prop :=
  offset+n ≤ bytes.size ∧ ∀ j < n, bytes[offset+j]? = some (m (src+j))

/-- A repeated literal loads its value once, even if a later store
would overwrite its source. -/
def fill (m : Memory) (src dst n : Nat) : Memory := fun i =>
  if dst ≤ i ∧ i < dst+n then m src else m i

/-- The existing output is unchanged. Only the new bytes need to
occupy the contiguous physical destination. -/
structure Appended (old output : ByteArray) (m : Memory) (dst n : Nat) : Prop where
  size : output.size = old.size+n
  prior : output.extract 0 old.size = old
  bytes : ∀ i < n, output[old.size+i]? = some (m (dst+i))

theorem Appended.same {old output : ByteArray} {m m' : Memory} {dst n : Nat}
    (appended : Appended old output m dst n)
    (same : ∀ i < n, m' (dst+i) = m (dst+i)) :
    Appended old output m' dst n := by
  refine ⟨appended.size, appended.prior, ?_⟩
  intro i hi
  rw [same i hi, appended.bytes i hi]

private theorem appended {m : Memory} {dst n : Nat} (old extra : ByteArray)
    (size : extra.size = n) (bytes : ∀ i < n, extra[i]? = some (m (dst+i))) :
    Appended old (old ++ extra) m dst n := by
  refine ⟨by rw [ByteArray.size_append, size], by simp [ByteArray.extract_append], ?_⟩
  intro i hi
  have bound : old.size+i < (old ++ extra).size := by rw [ByteArray.size_append]; omega
  rw [← bytes i hi, getElem?_pos (old ++ extra) (old.size+i) bound,
    getElem?_pos extra i (by omega),
    ByteArray.getElem_append_right (by omega)]
  simp

theorem read_plain {m : Memory} {src offset n : Nat} {bytes : ByteArray}
    (old : ByteArray) (dst : Nat) (backed : PlainAt m src bytes offset n) :
    ∃ output, read (.plain bytes offset) old n = some (.plain bytes (offset+n), output) ∧
      Appended old output (copyBytes m src dst n) dst n := by
  have size : (bytes.extract offset (offset+n)).size = n := by
    rw [ByteArray.size_extract, Nat.min_eq_left backed.1, Nat.add_sub_cancel_left]
  refine ⟨_, rfl, appended old _ size ?_⟩
  intro i hi
  have bound : offset+i < bytes.size := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) backed.1
  rw [copyBytes, if_pos (by omega), Nat.add_sub_cancel_left, ← backed.2 i hi,
    getElem?_pos (bytes.extract offset (offset+n)) i (by omega),
    ByteArray.getElem_extract, getElem?_pos bytes (offset+i) bound]

theorem read_repeated {m : Memory} {src : Nat} {value : UInt8}
    (old : ByteArray) (dst n : Nat) (backed : m src = value) :
    ∃ output, read (.repeated value) old n = some (.repeated value, output) ∧
      Appended old output (fill m src dst n) dst n := by
  have size : (ByteArray.mk (Array.replicate n value)).size = n := Array.size_replicate
  refine ⟨_, rfl, appended old _ size ?_⟩
  intro i hi
  rw [fill, if_pos (by omega), backed]
  change (Array.replicate n value)[i]? = some value
  rw [Array.getElem?_replicate, if_pos hi]

end RegScript.RVCopyLiterals
