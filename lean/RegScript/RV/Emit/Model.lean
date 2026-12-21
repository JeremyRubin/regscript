import RegScript.RV.Emit.Plain
import RegScript.RV.Emit.Repeat

namespace RegScript.RVEmitLiterals
open RV64 RV64.FullFrame Zstd.LiteralSource
open RVCopyLiterals (Host PlainAt Appended read_plain read_repeated fill)

set_option maxRecDepth 8192

variable {host : Host} {r : Registers} {m : RAM} {f out lit base pos n left src : Nat}

/-- A plain copy reads the original bytes, including on the direct
single-byte path. Only a call to memcpy requires disjoint input. -/
theorem drive_plain {bytes : ByteArray} {offset : Nat} (old : ByteArray)
    (valid : host.Valid (r 1)) (h : Input r m f out lit base pos n left src 0)
    (fits : src+n < 2^64) (apart : n ≠ 1 → (base+pos)+n ≤ src ∨ src+n ≤ (base+pos))
    (away : src+n ≤ f ∨ f+112 ≤ src) (stable : src+n ≤ out+8 ∨ out+12 ≤ src)
    (backed : PlainAt m src bytes offset n) :
    let run := serve host 22 ((linked emitLiteralsBytes 57 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 4 (out+8) = pos+n ∧
      readLE run.2 8 lit = src+n ∧ readLE run.2 4 (lit+12) = left-n ∧
      ∃ output, read (.plain bytes offset) old n = some (.plain bytes (offset+n), output) ∧
        Appended old output run.2 (base+pos) n := by
  have saved : PlainAt (advanced r f m out pos n) src bytes offset n := by
    refine ⟨backed.1, ?_⟩
    intro i hi
    rw [advanced, store_outside _ _ _ _ _ (by omega), savedRam,
      saves_outside _ _ _ _ (by omega), backed.2 i hi]
  obtain ⟨output, spec, appended⟩ := read_plain old (base+pos) saved
  refine (drive_copy valid h fits apart).imp_right ?_
  intro after
  rw [after]
  have small := h.bounds.small
  refine ⟨?_, ?_, read_store _ 4 (lit+12) (left-n) (by omega), output, spec, appended.same ?_⟩
  · have := h.separateLit
    have separate := h.outputAway
    refine Eq.trans (read_same _ _ ?_) (read_store (savedRam r f m) 4 (out+8) (pos+n) h.limit)
    intro p lo hi
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
      FourHNative.copyBytes, if_neg (by omega)]
    rfl
  · refine Eq.trans (read_same _ _ ?_)
      (read_store (FourHNative.copyBytes (advanced r f m out pos n) src (base+pos) n) 8 lit (src+n) fits)
    intro p lo hi
    exact store_outside _ _ _ _ _ (by omega)
  · intro i hi
    have := h.recordAway
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

/-- The repeated value comes from one byte fetched before the fill.
It may lie inside the destination span. -/
theorem drive_repeated (old : ByteArray)
    (valid : host.Valid (r 1)) (h : Input r m f out lit base pos n left src 1)
    (away : src < f ∨ f+112 ≤ src) (stable : src < out+8 ∨ out+12 ≤ src) :
    let run := serve host 20 ((linked emitLiteralsBytes 37 r).drive m)
    Returned r 1 run.1 ∧ readLE run.2 4 (out+8) = pos+n ∧
      readLE run.2 8 lit = src ∧ readLE run.2 4 (lit+12) = left-n ∧
      ∃ output, read (.repeated (m src)) old n = some (.repeated (m src), output) ∧
        Appended old output run.2 (base+pos) n := by
  have byte : advanced r f m out pos n src = m src := by
    rw [advanced, store_outside _ _ _ _ _ (by omega)]
    exact saves_outside r f m src away
  obtain ⟨output, spec, appended⟩ := read_repeated old (base+pos) n byte
  refine (drive_fill valid h).imp_right ?_
  intro after
  rw [after]
  have small := h.bounds.small
  have sep := h.recordAway
  refine ⟨?_, ?_, read_store _ 4 (lit+12) (left-n) (by omega), output, spec, appended.same ?_⟩
  · have := h.separateLit
    have separate := h.outputAway
    refine Eq.trans (read_same _ _ ?_) (read_store (savedRam r f m) 4 (out+8) (pos+n) h.limit)
    intro p lo hi
    rw [store_outside _ _ _ _ _ (by omega), fill, if_neg (by omega)]
    rfl
  · refine Eq.trans (read_same _ _ ?_) h.source_saved
    intro p lo hi
    rw [store_outside _ _ _ _ _ (by omega), fill, if_neg (by omega)]
  · intro i hi
    exact store_outside _ _ _ _ _ (by omega)

end RegScript.RVEmitLiterals
