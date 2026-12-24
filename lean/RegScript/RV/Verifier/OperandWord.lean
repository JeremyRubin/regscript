import RegScript.RV.Verifier.OperandReader
import RegScript.Header

/-! Relate the Fin 256 reader used for directory words to an
ordinary byte suffix. The only stores are to the reader position
and the four-byte destination. -/
namespace RegScript.RV64.Verifier.OperandReader

open Compute (Byte)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def word32 (bs : List UInt8) : Option (Nat × List UInt8) :=
  (RegScript.Header.readU32 (bs.map UInt8.toFin)).map fun q => (q.1, q.2.map UInt8.ofFin)

variable {rd p n dst stop k : Nat} {m a : RAM} {bs : List UInt8}

theorem fin_bytes (h : OperandReader rd p n m bs) (i : Nat) (b : Byte)
    (found : (bs.map UInt8.toFin)[i]? = some b) :
    readLE m 1 (p+(n-bs.length)+i) = b.val := by
  rw [List.getElem?_map] at found
  obtain ⟨x, atIndex, rfl⟩ := Option.map_eq_some_iff.mp found
  exact h.bytes _ _ atIndex

theorem drop_bytes (bs : List UInt8) (k : Nat) :
    ((bs.map UInt8.toFin).drop k).map UInt8.ofFin = bs.drop k := by
  rw [← List.map_drop, List.map_map]
  exact List.map_id _

/-- Recover the unread suffix from the final cursor, even if the
callee also updated an unrelated range such as a stack frame. -/
theorem after_read (h : OperandReader rd p n m bs) (count : k ≤ bs.length)
    (away : stop ≤ rd ∨ rd+24 ≤ dst) (other : stop ≤ p ∨ p+n ≤ dst)
    (index : readLE a 8 (rd+16) = n-bs.length+k)
    (same : ∀ i, (i < rd+16 ∨ rd+24 ≤ i) → (i < dst ∨ stop ≤ i) → a i = m i) :
    OperandReader rd p n a (bs.drop k) := by
  have next := h.skip count
  have := h.remaining
  have := h.separate
  refine ⟨h.room, h.range, h.separate, next.remaining, ?_, ?_, ?_, ?_⟩
  · exact (read_same _ _ fun i _ _ => same i (by omega) (by omega)).trans h.data
  · exact (read_same _ _ fun i _ _ => same i (by omega) (by omega)).trans h.size
  · rw [index, List.length_drop]; omega
  intro i x found
  have := (List.getElem?_eq_some_iff.mp found).1
  have := next.remaining
  refine (read_same _ _ ?_).trans (next.bytes i x found)
  intro j lo hi
  exact (same j (by omega) (by omega)).trans (store_outside _ _ _ _ _ (by omega)).symm

end RegScript.RV64.Verifier.OperandReader
