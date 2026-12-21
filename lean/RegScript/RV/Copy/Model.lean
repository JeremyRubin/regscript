import RegScript.RV.Copy.Plain
import RegScript.RV.Copy.Repeat

namespace RegScript.RVCopyLiterals
open RV64 Zstd.LiteralSource

set_option maxRecDepth 8192

variable {host : Host} {r : Registers} {m : RAM} {f lit dst n left src : Nat}

/-- A plain copy reads the original bytes, including on the direct
single-byte path. Only a call to memcpy requires disjoint input. -/
theorem drive_plain {bytes : ByteArray} {offset : Nat} (old : ByteArray)
    (valid : host.Valid (r 1)) (h : Input r m f lit dst n left src 0)
    (fits : src+n < 2^64) (apart : n ≠ 1 → dst+n ≤ src ∨ src+n ≤ dst)
    (away : src+n ≤ f ∨ f+64 ≤ src) (backed : PlainAt m src bytes offset n) :
    let run := serve host (r 1) ((linked copyLiteralsBytes 35 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 8 lit = src+n ∧ readLE run.2 4 (lit+12) = left-n ∧
      ∃ output, read (.plain bytes offset) old n = some (.plain bytes (offset+n), output) ∧
        Appended old output run.2 dst n := by
  have saved : PlainAt (savedRam r f m) src bytes offset n := by
    refine ⟨backed.1, ?_⟩
    intro i hi
    rw [savedRam, saves_outside _ _ _ _ (by omega), backed.2 i hi]
  obtain ⟨out, spec, appended⟩ := read_plain old dst saved
  refine (drive_copy valid h fits apart).imp_right ?_
  intro after
  rw [after]
  have small := h.bounds.small
  refine ⟨?_, read_store _ 4 (lit+12) (left-n) (by omega), out, spec, appended.same ?_⟩
  · refine Eq.trans (read_same _ _ ?_)
      (read_store (FourHNative.copyBytes (savedRam r f m) src dst n) 8 lit (src+n) fits)
    intro p lo hi
    exact store_outside _ _ _ _ _ (by omega)
  · intro i hi
    have := h.recordAway
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

/-- The repeated value comes from one byte fetched before the fill.
It may lie inside the destination span. -/
theorem drive_repeated (old : ByteArray)
    (valid : host.Valid (r 1)) (h : Input r m f lit dst n left src 1)
    (away : src < f ∨ f+64 ≤ src) :
    let run := serve host (r 1) ((linked copyLiteralsBytes 23 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 8 lit = src ∧ readLE run.2 4 (lit+12) = left-n ∧
      ∃ output, read (.repeated (m src)) old n = some (.repeated (m src), output) ∧
        Appended old output run.2 dst n := by
  obtain ⟨out, spec, appended⟩ := read_repeated old dst n (saves_outside r f m src away)
  refine (drive_fill valid h).imp_right ?_
  intro after
  rw [after]
  have small := h.bounds.small
  have sep := h.recordAway
  refine ⟨?_, read_store _ 4 (lit+12) (left-n) (by omega), out, spec, appended.same ?_⟩
  · refine Eq.trans (read_same _ _ ?_) h.source_saved
    intro p lo hi
    rw [store_outside _ _ _ _ _ (by omega), fill, if_neg (by omega)]
  · intro i hi
    exact store_outside _ _ _ _ _ (by omega)

end RegScript.RVCopyLiterals
