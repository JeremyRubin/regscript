import RegScript.RVLiteral
import RegScript.RVRam

namespace RegScript.RVReader
open RV64

/-- Skipping a literal only needs the reader's length and position.
The null output path never fetches a data pointer or payload byte.
A failed skip preserves all memory, and a successful skip changes
at most the eight bytes containing the position. -/
theorem drive_literal (s : Registers) (r pos n : Nat) (wire : Bytes) {mem : RAM}
    (ra : ReturnAddress 27 (s 1)) (reader : r+24 ≤ 2^64) (count : n < 2^64)
    (length : pos+wire.length < 2^64)
    (len : readLE mem 8 (r+8) = pos+wire.length) (cursor : readLE mem 8 (r+16) = pos) :
    let run := (linked skipLiteralBytes 17 (put (put s 10 r) 11 n)).drive mem
    Returned s (if (Wire.fixed n wire).isSome then 1 else 0) run.1 ∧
      readLE run.2 8 (r+16) = (if n ≤ wire.length then pos+n else pos) ∧
      (wire.length < n → run.2 = mem) ∧
      ∀ p, p < r+16 ∨ r+24 ≤ p → run.2 p = mem p := by
  have trace := call_literal s r 0 pos n wire ra reader count length (by omega)
  have ok : consistent (literalEvents r 0 pos n wire) mem := by
    by_cases fits : n ≤ wire.length <;>
      simp [literalEvents, takeEvents, Wire.span, fits, header, consistent, len, cursor]
  obtain ⟨result, stores⟩ := reaches_drive trace ok
  refine ⟨result, ?_⟩
  rw [stores]
  by_cases fits : n ≤ wire.length
  · simp [literalEvents, takeEvents, Wire.span, fits, header, applyStores,
      Nat.min_eq_left fits, show ¬wire.length < n by omega]
    exact ⟨read_store _ _ _ _ (by omega), fun p outside => store_outside _ _ _ _ p (by omega)⟩
  · simp [literalEvents, fits, header, applyStores, cursor]

end RegScript.RVReader
