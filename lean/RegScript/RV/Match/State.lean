import RegScript.RV.Match.Protect
import RegScript.RV.Match.Layout

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd

/-- Installing a destination and recording the optional last-use mark
leave the physical byte array unchanged until the copy begins. -/
theorem LoopState.marked {r : Registers} {h : Prefix} {f out base start last pos dist : Nat}
    {original initial bytes mem after : RAM}
    (prior : LoopState r h f out base start last pos original initial bytes mem)
    (layout : Layout r h f out base start last)
    (updated : RVDestination.post mem after (schedule h) out base pos)
    (present : pos < h.size) :
    ∀ i < min h.size 131072, markUse after last pos dist (base+i) =
      Physical.replay (pageSlot wordRead (schedule h)) initial bytes pos i := by
  intro i bound
  have outside := layout.outAway
  have same := updated.outside (base+i) (by omega)
  refine Eq.trans ?_ (same.trans (prior.history i bound))
  rw [markUse]
  split
  · rfl
  · rename_i enabled
    have away := (layout.table ((pos-dist)/2048) (by omega)).2.2.2.2 enabled
    exact store_outside _ _ _ _ _ (by omega)

/-- Combine the replay result for one fragment with the position store.
The next iteration sees the enlarged logical history and the same saved
frame, visitor and last-use pointer. -/
theorem LoopState.advance {r : Registers} {h : Prefix}
    {f out base start last pos dist dst n : Nat} {original initial bytes mem after : RAM}
    (prior : LoopState r h f out base start last pos original initial bytes mem)
    (layout : Layout r h f out base start last)
    (updated : RVDestination.post mem after (schedule h) out base pos)
    (lo : base ≤ dst) (hi : dst+n ≤ base+min h.size 131072)
    (nonempty : 0 < n) (inside : pos%2048+n ≤ 2048)
    (within : pos+n ≤ h.size) (cap : h.size ≤ 4000000)
    (replay : ∀ i < min h.size 131072,
      Physical.filled (markUse after last pos dist) bytes pos dist dst n (base+i) =
        Physical.replay (pageSlot wordRead (schedule h)) initial
          (ZstdCopy.copy bytes pos dist n) (pos+n) i) :
    let m := Physical.filled (markUse after last pos dist) bytes pos dist dst n
    readLE m 4 (out+8) = pos ∧
      (∀ p, f ≤ p → p < f+112 → m p = applyStores (saves r f) original p) ∧
      LoopState r h f out base start last (pos+n) original initial
        (ZstdCopy.copy bytes pos dist n) (storeLE m 4 (out+8) (pos+n)) := by
  intro m
  obtain ⟨_, apart, stackAway, markAway, _⟩ := layout.table ((pos-dist)/2048) (by omega)
  have size : (schedule h).size = h.tape.length := by simp [schedule, ByteArray.size]
  obtain ⟨cursor, _, stack, init, _, pointer⟩ :=
    @continued f out base (min h.size 131072) dst start pos dist last n mem after bytes
      (schedule h) prior.init updated lo hi layout.output layout.frameAway layout.outAway
      apart stackAway (by rw [size]; exact layout.separate) (by rw [size]; exact layout.tapeAway)
      (by rw [size]; exact markAway) nonempty inside (Nat.le_trans within cap)
  have saved (p : Nat) (lower : f ≤ p) (upper : p < f+112) :
      m p = applyStores (saves r f) original p :=
    (stack p lower upper).trans (prior.saved p lower upper)
  refine ⟨cursor, saved, init, pointer.trans prior.pointer, ?_, ?_⟩
  · intro p lower upper
    have away := layout.output
    exact (store_outside _ _ _ _ _ (by omega)).trans (saved p lower upper)
  · intro i bound
    have away := layout.outAway
    exact (store_outside _ _ _ _ _ (by omega)).trans (replay i bound)

/-- The callback can keep its own state outside the decoder's spans. -/
theorem LoopState.after_return {r : Registers} {h : Prefix}
    {f out base start last pos : Nat} {original initial bytes m ram : RAM}
    (prior : LoopState r h f out base start last pos original initial bytes m)
    (intact : Protected h f out base start last m ram) :
    LoopState r h f out base start last pos original initial bytes ram :=
  ⟨intact.initial prior.init,
    (intact.record_read (by omega) (by omega)).trans prior.pointer,
    fun p lo hi => (intact.frame p lo hi).trans (prior.saved p lo hi),
    fun i hi => (intact.buffer i hi).trans (prior.history i hi)⟩

end RegScript.RVPagedMatch
