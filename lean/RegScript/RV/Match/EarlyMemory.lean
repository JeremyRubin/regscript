import RegScript.RV.Match.Early
import RegScript.RV.Match.Layout
import RegScript.RV.Match.Memory
import RegScript.RV.Match.Observer

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd

set_option maxRecDepth 8192

/-- An early return may read the cursor once. Its only stores are the
register spills, and every reload comes from those spills. -/
private theorem drive_early {r : Registers} {f out pos result : Nat} {mem : RAM} {t : Trace}
    (fits : ∀ i, r i < 2^64) (output : f+112 ≤ out ∨ out+184 ≤ f)
    (cursor : readLE mem 4 (out+8) = pos)
    (trace : t.reaches (saves r f ++ loads r f) (Returned r result) ∨
      t.reaches (saves r f ++ .read 4 (out+8) pos :: loads r f) (Returned r result)) :
    Returned r result (t.drive mem).1 ∧ (t.drive mem).2 = applyStores (saves r f) mem := by
  have restore : consistent (loads r f) (applyStores (saves r f) mem) :=
    loads_consistent (mem := mem) fits fun _ _ _ => rfl
  have saved := saves_consistent r f mem
  rcases trace with fast | checked
  · obtain ⟨ret, stores⟩ := reaches_drive fast ((consistent_append _ _ _).mpr ⟨saved, restore⟩)
    rw [stores_append, applyStores_loads] at stores
    exact ⟨ret, stores⟩
  · have position : readLE (applyStores (saves r f) mem) 4 (out+8) = pos :=
      (read_same _ _ fun p _ _ => saves_outside _ _ _ p (by omega)).trans cursor
    obtain ⟨ret, stores⟩ := reaches_drive checked
      ((consistent_append _ _ _).mpr ⟨saved, position, restore⟩)
    rw [stores_append, applyStores, applyStores_loads] at stores
    exact ⟨ret, stores⟩

theorem drive_bad_distance {r : Registers} {f out base start last pos dist : Nat}
    {h : Prefix} {mem : RAM} (layout : Layout r h f out base start last)
    (arg : r 10 = out) (offset : r 11 = dist) (cursor : readLE mem 4 (out+8) = pos)
    (bad : dist = 0 ∨ 16384 < dist ∨ pos < dist) :
    let run := (linked emitPagedMatchBytes 120 r).drive mem
    Returned r 0 run.1 ∧ run.2 = applyStores (saves r f) mem := by
  refine drive_early (t := linked emitPagedMatchBytes 120 r)
    layout.fits layout.output cursor ?_
  by_cases zero : dist = 0
  · exact .inl (call_zero_distance r f 87 layout.addr layout.space layout.stack layout.fits
      (offset.trans zero))
  by_cases far : 16384 < dist
  · exact .inl (call_distance_past_window r f 84 layout.addr layout.space layout.stack layout.fits
      (by omega))
  have record := layout.record
  exact .inr (call_distance_past_output r 82 (by omega) (by omega) (by omega)
    layout.addr layout.space layout.stack layout.fits arg offset)

/-- A valid empty match preserves the complete output state, including
the observer and the optional last-use pointer. -/
theorem drive_empty {r : Registers} {f out base start last pos dist visitor ctx : Nat}
    {h : Prefix} {mem : RAM} (layout : Layout r h f out base start last)
    (arg : r 10 = out) (offset : r 11 = dist) (small : pos ≤ 4000000)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos) (empty : r 12 = 0)
    (init : RVDestination.Initial mem (schedule h) out base start pos)
    (pointer : readLE mem 8 (out+176) = last) (observe : Observer mem out h.size visitor ctx) :
    let run := (linked emitPagedMatchBytes 120 r).drive mem
    Returned r 1 run.1 ∧ run.2 = applyStores (saves r f) mem ∧
      RVDestination.Initial run.2 (schedule h) out base start pos ∧
      readLE run.2 8 (out+176) = last ∧ Observer run.2 out h.size visitor ctx := by
  have record := layout.record
  have output := layout.output
  have trace := call_empty_match r 79 (by omega) (by omega) positive window valid
    layout.addr layout.space layout.stack layout.fits arg offset empty
  obtain ⟨ret, stores⟩ := drive_early (t := linked emitPagedMatchBytes 120 r)
    (result := 1) layout.fits output init.position (.inr trace)
  refine ⟨ret, stores, ?_⟩
  rw [stores]
  have data : f+112 ≤ start ∨ start+(schedule h).size ≤ f := by
    simpa [schedule, ByteArray.size] using layout.data
  refine ⟨saved_initial r (by omega) data init, ?_, observe.same ?_⟩
  · exact (read_same _ _ fun p _ _ => saves_outside _ _ _ p (by omega)).trans pointer
  · intro p zone
    exact saves_outside _ _ _ _ (by omega)

end RegScript.RVPagedMatch
