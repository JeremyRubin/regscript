import RegScript.RV.Match.Access

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd
open RVDestination (ownerPtr Initial post)

/-- After the first fragment, the frame is already saved. The loop
installs the destination, reads the source owner from that updated
record, and optionally records the source page's last use. -/
theorem loop_memory {out base start pos dist last : Nat} {body physical h} {mem : RAM}
    (ok : admit body physical = some h) (present : pos < h.size)
    (room : base+min h.size 131072 ≤ 2^64)
    (separate : out+184 ≤ start ∨ start+h.tape.length ≤ out)
    (apart : last ≠ 0 → last+2*((pos-dist)/2048)+2 ≤ out ∨ out+184 ≤ last+2*((pos-dist)/2048))
    (init : Initial mem (schedule h) out base start pos)
    (pointer : readLE mem 8 (out+176) = last) :
    let tape := schedule h
    let dst := RVDestination.events tape out base start pos
    let after := applyStores dst mem
    let ptr := ownerPtr out (pageSlot wordRead tape ((pos-dist)/2048))
    let transcript := dst ++ (events tape out start ((pos-dist)/2048) ++
      .read 2 ptr (readLE after 2 ptr) :: fragmentEvents out base last pos dist)
    post mem after tape out base pos ∧ consistent transcript mem ∧
      applyStores transcript mem = markUse after last pos dist := by
  intro tape dst after ptr transcript
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  have here : pos/2048*Native.page < h.size := by unfold Native.page; omega
  obtain ⟨reads, writes⟩ := RVDestination.memory init
    (Nat.lt_of_lt_of_le present (prefix_bounds ok).2.1)
    (RVDestination.address_bound present room) (by rw [size]; exact read_bounds ok here)
  have src : (pos-dist)/2048*Native.page < h.size := by unfold Native.page; omega
  obtain ⟨lookup, same⟩ := RVDestination.source_memory ok src (by omega) init writes
  have lastPtr : readLE after 8 (out+176) = last :=
    (read_same _ _ fun p _ _ => writes.outside p (by omega)).trans pointer
  have buffer : readLE after 8 out = base :=
    (read_same _ _ fun p _ _ => writes.outside p (by omega)).trans init.buffer
  obtain ⟨checked, stored⟩ := fragment_fields apart lastPtr buffer
  refine ⟨writes, ?_⟩
  simp only [transcript, dst, tape, consistent_append, stores_append, reads, lookup, same,
    consistent, applyStores, true_and]
  exact ⟨⟨rfl, checked⟩, stored⟩

end RegScript.RVPagedMatch
