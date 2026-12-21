import RegScript.RV.Emit.Source

namespace RegScript.RVEmitLiterals
open RV64 Zstd Zstd.LiteralSource
open RVCopyLiterals (request_zero)

/-- A zero-byte request keeps all live lanes. A zero-length plain or
repeated segment is consumed, with the literal count already at zero. -/
theorem Loaded.idle {m : RAM} {sp out lit base cap header left : Nat} {ss : List Segment}
    (loaded : Loaded m sp out lit base cap header left ss) (old : ByteArray) :
    ∃ rest, copy old 0 ss = some (old, rest) ∧ Loaded m sp out lit base cap header left rest := by
  cases loaded with
  | empty count => exact ⟨[], rfl, .empty count⟩
  | coded h => exact ⟨_, request_zero h.table.filled old _ h.cursors.live, .coded h⟩
  | plain raw fits backed =>
    cases left with
    | zero => exact ⟨[], by simp [copy, LiteralSource.read, finished, guard], .empty raw.count⟩
    | succ _ => exact ⟨_, by simp [copy, LiteralSource.read], .plain raw fits backed⟩
  | repeated rle byte =>
    have same : old ++ ByteArray.mk #[] = old := ByteArray.append_empty
    cases left with
    | zero => exact ⟨[], by simp [copy, LiteralSource.read, finished, guard, same], .empty rle.count⟩
    | succ _ => exact ⟨_, by simp [copy, LiteralSource.read, same], .repeated rle byte⟩

end RegScript.RVEmitLiterals
