import RegScript.RV.Emit.Source

namespace RegScript.RVEmitLiterals
open RV64 Zstd.LiteralSource
open FourHNative (copyBytes)
open RVCopyLiterals (Appended PlainAt fill read_plain read_repeated)

variable {m : RAM} {sp out lit base cap src dst n left : Nat}

/-- Exact exhaustion removes the segment, while partial requests keep
the updated source and its unread length for the next page. -/
private theorem flat_result {header : Nat} {old output : ByteArray} {source cursor : Source}
    (enough : n ≤ left) (step : read source old n = some (cursor, output))
    (done : finished cursor) (count : readLE m 4 (lit+12) = left-n)
    (next : n < left → Loaded m sp out lit base cap header (left-n) [⟨cursor, left-n⟩]) :
    ∃ rest, copy old n [⟨source, left⟩] = some (output, rest) ∧
      Loaded m sp out lit base cap header (left-n) rest := by
  by_cases short : n < left
  · exact ⟨_, by simp [copy, Nat.min_eq_left enough, step, short], next short⟩
  · refine ⟨[], ?_, ?_⟩
    · simp [copy, Nat.min_eq_left enough, step, short, guard, done]
    · rw [show left-n = 0 by omega]
      exact .empty (count.trans (by omega))

/-- Raw literals advance the byte pointer and the logical offset by
the same count. The remaining source stays outside every page slot. -/
theorem flat_plain {bytes : ByteArray} {offset : Nat} (header : Nat) (old : ByteArray)
    (raw : Flat m sp out lit base cap src left left 0)
    (fits : src+left < 2^64) (backed : PlainAt m src bytes offset left)
    (enough : n ≤ left) (small : left < 2^31) (lo : base ≤ dst) (hi : dst+n ≤ base+cap)
    (apart : lit+92 ≤ base ∨ base+cap ≤ lit) :
    let after := storeLE (storeLE (copyBytes m src dst n) 8 lit (src+n)) 4 (lit+12) (left-n)
    ∃ output rest, copy old n [⟨.plain bytes offset, left⟩] = some (output, rest) ∧
      Appended old output after dst n ∧
      Loaded after sp out lit base cap header (left-n) rest := by
  intro after
  obtain ⟨limit, data⟩ := backed
  have span : PlainAt m src bytes offset n :=
    ⟨by omega, fun j hj => data j (by omega)⟩
  obtain ⟨output, step, appended⟩ := read_plain old dst span
  have count : readLE after 4 (lit+12) = left-n := read_store _ _ _ _ (by omega)
  have buffer := raw.buffer
  have record := raw.record
  have raw' : Flat after sp out lit base cap (src+n) (left-n) (left-n) 0 := by
    have stable := raw.stable
    refine ⟨?_, ?_, count, by unfold StableSpan at stable ⊢; omega, by omega, by omega⟩
    · refine Eq.trans (read_same _ _ ?_) (read_store (copyBytes m src dst n) 8 lit (src+n) (by omega))
      intro p low high
      exact store_outside _ _ _ _ _ (by omega)
    · refine Eq.trans (read_same _ _ ?_) raw.mode
      intro p low high
      unfold after
      rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
        copyBytes, if_neg (by omega)]
  have bytes' : PlainAt after (src+n) bytes (offset+n) (left-n) := by
    refine ⟨by omega, ?_⟩
    intro j hj
    unfold after
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      copyBytes, if_neg (by omega), Nat.add_assoc, Nat.add_assoc, data _ (by omega)]
  obtain ⟨rest, result, loaded⟩ := flat_result (header := header) enough step rfl count
    (fun _ => .plain raw' (by omega) bytes')
  refine ⟨output, rest, result, appended.same ?_, loaded⟩
  intro i hi'
  unfold after
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

/-- A repeated run keeps the same input byte across page boundaries.
Only the remaining count in the literal record changes. -/
theorem flat_repeated {value : UInt8} (header : Nat) (old : ByteArray)
    (rle : Flat m sp out lit base cap src 1 left 1) (byte : m src = value)
    (enough : n ≤ left) (small : left < 2^31) (lo : base ≤ dst) (hi : dst+n ≤ base+cap)
    (apart : lit+92 ≤ base ∨ base+cap ≤ lit) :
    let after := storeLE (fill m src dst n) 4 (lit+12) (left-n)
    ∃ output rest, copy old n [⟨.repeated value, left⟩] = some (output, rest) ∧
      Appended old output after dst n ∧
      Loaded after sp out lit base cap header (left-n) rest := by
  intro after
  obtain ⟨output, step, appended⟩ := read_repeated old dst n byte
  have count : readLE after 4 (lit+12) = left-n := read_store _ _ _ _ (by omega)
  have unchanged (p : Nat) (low : lit ≤ p) (high : p < lit+12) : after p = m p := by
    unfold after
    rw [store_outside _ _ _ _ _ (by omega), fill, if_neg (by omega)]
  have rle' : Flat after sp out lit base cap src 1 (left-n) 1 :=
    ⟨(read_same _ _ (fun p a b => unchanged p a (by omega))).trans rle.pointer,
      (read_same _ _ (fun p a b => unchanged p (by omega) (by omega))).trans rle.mode,
      count, rle.stable, rle.buffer, rle.record⟩
  have byte' : after src = value := by
    have buffer := rle.buffer
    have record := rle.record
    unfold after
    rw [store_outside _ _ _ _ _ (by omega), fill, if_neg (by omega), byte]
  obtain ⟨rest, result, loaded⟩ := flat_result (header := header) enough step rfl count
    (fun _ => .repeated rle' byte')
  refine ⟨output, rest, result, appended.same ?_, loaded⟩
  intro i hi'
  exact store_outside _ _ _ _ _ (by omega)

end RegScript.RVEmitLiterals
