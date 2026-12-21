import RegScript.RV.Match.Layout
import RegScript.RV.Match.Access

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (ownerPtr post)

/-- On the rejection path the new destination owner may already be
installed. The source check and frame reloads leave both the cursor
and the destination update intact. -/
theorem stale_memory {r : Registers} {f out base start last pos dist : Nat}
    {body physical h} {original initial bytes mem : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (layout : Layout r h f out base start last)
    (state : LoopState r h f out base start last pos original initial bytes mem) :
    let tape := schedule h
    let dst := RVDestination.events tape out base start pos
    let after := applyStores dst mem
    let ptr := ownerPtr out (pageSlot wordRead tape ((pos-dist)/2048))
    let transcript := dst ++ (events tape out start ((pos-dist)/2048) ++
      .read 2 ptr (readLE after 2 ptr) :: loads r f)
    post mem after tape out base pos ∧ consistent transcript mem ∧
      applyStores transcript mem = after ∧ readLE after 4 (out+8) = pos := by
  intro tape dst after ptr transcript
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  have here : pos/2048*Native.page < h.size := by unfold Native.page; omega
  obtain ⟨reads, writes⟩ := RVDestination.memory state.init
    (Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1)
    (RVDestination.address_bound present layout.room) (by rw [size]; exact read_bounds ok here)
  have src : (pos-dist)/2048*Native.page < h.size := by unfold Native.page; omega
  have separate := layout.separate
  obtain ⟨lookup, same⟩ := RVDestination.source_memory ok src (by omega) state.init writes
  have restored : consistent (loads r f) after := by
    refine loads_consistent (mem := original) layout.fits ?_
    intro p lo hi
    have away := layout.output
    exact (writes.outside p (by omega)).trans (state.saved p lo hi)
  have cursor : readLE after 4 (out+8) = pos :=
    (read_same _ _ fun p _ _ => writes.outside p (by omega)).trans state.init.position
  refine ⟨writes, ?_⟩
  simp only [transcript, dst, tape, consistent_append, stores_append, reads, lookup, same,
    consistent, applyStores, true_and]
  exact ⟨⟨rfl, restored⟩, applyStores_loads r f after, cursor⟩

end RegScript.RVPagedMatch
