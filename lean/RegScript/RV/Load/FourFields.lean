import RegScript.RV.Load.Spans

namespace RegScript.RVReadLiterals
open RV64 Zstd RestrictedC

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

structure CursorAt (m : RAM) (lit i ptr bits : Nat) : Prop where
  address : readLE m 8 (lit+16*i+16) = ptr
  count : readLE m 4 (lit+16*i+24) = bits

theorem Span.small {input : ByteArray} {off : Nat} {a : ByteArray × Nat}
    (span : Span input off a) (small : input.size ≤ 4000000) : a.2 < 2^31 := by
  have := span.bound
  exact (marker_bounds span.marker (by omega)).2

/-- Read back all four cursors and the three segment fields. The
fourth pointer is stored even if that lane has no symbols to emit. -/
theorem Four.Spans.fields {v : Four} {input : ByteArray} {count src : Nat}
    (spans : v.Spans input count) (m : RAM) (lit : Nat)
    (fits : src+input.size < 2^64) (small : input.size ≤ 4000000) (short : count < 2^31) :
    let width := zstdLiteralProgram.segment count
    let after := v.memory (segmentMemory m lit width) lit src
    CursorAt after lit 0 (src+6) v.a.2 ∧
    CursorAt after lit 1 (src+(6+v.a.1.size)) v.b.2 ∧
    CursorAt after lit 2 (src+(6+v.a.1.size+v.b.1.size)) v.c.2 ∧
    CursorAt after lit 3 (src+(6+v.a.1.size+v.b.1.size+v.c.1.size)) v.d.2 ∧
    readLE after 4 (lit+80) = 0 ∧ readLE after 4 (lit+84) = width ∧
    readLE after 4 (lit+88) = width := by
  intro width after
  have last := spans.d.bound
  have narrow : width < 2^31 := by change (count+3)/4 < 2^31; omega
  have sa := spans.a.small small
  have sb := spans.b.small small
  have sc := spans.c.small small
  have sd := spans.d.small small
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    simp only [after, memory, segmentMemory, fourthMemory, spans.d.marker, startMemory,
      Jump.writes, Jump.field, Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc, Nat.add_zero]
  · iterate 7 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 6 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 5 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 4 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 3 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 2 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 1 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · exact read_store _ _ _ _ (by omega)
  · iterate 10 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 9 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 8 rw [read_other _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)

end RegScript.RVReadLiterals
