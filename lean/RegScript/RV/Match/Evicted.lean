import RegScript.RV.Match.Next

/-! A later destination can evict a source needed by the same match.
On failure the linked image reloads the original frame and returns
zero before recording a use or issuing another copy. -/
namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open RVDestination (ownerPtr)

set_option maxRecDepth 8192

def staleEvents (r : Registers) (f out base start pos dist : Nat) (tape : ByteArray)
    (after : RAM) :=
  let ptr := ownerPtr out (pageSlot wordRead tape ((pos-dist)/2048))
  RVDestination.events tape out base start pos ++
    (events tape out start ((pos-dist)/2048) ++ .read 2 ptr (readLE after 2 ptr) :: loads r f)

theorem reenter_stale {r s : Registers} {f out base start last pos dist len : Nat}
    {body physical h} {after : RAM} (k : Nat)
    (ok : admit body physical = some h) (present : pos < h.size) (valid : dist ≤ pos)
    (layout : Layout r h f out base start last)
    (frame : CopyFrame r f out len s) (offset : s 9 = dist)
    (owners : RVDestination.Owners after out (pageSlot wordRead (schedule h)) (pos/2048+1))
    (stale : ¬available (pageSlot wordRead (schedule h)) pos dist) :
    (execute rv code (k+71) 40 s).reaches
      (staleEvents r f out base start pos dist (schedule h) after) (Returned r 0) := by
  let ptr := ownerPtr out (pageSlot wordRead (schedule h) ((pos-dist)/2048))
  have record : out+160 ≤ 2^64 := by have := layout.record; omega
  refine lookup_loop (s := s) (k+16+6) (rest := .read 2 ptr (readLE after 2 ptr) :: loads r f)
    ok present valid record layout.room layout.backing frame.output offset frame.threshold
    frame.limit frame.length frame.size ?_
  intro n u fuel kept ready
  obtain ⟨j,rfl⟩ : ∃ j, n = j+16+6 := ⟨n-22, by omega⟩
  refine reject_stale r u j record layout.addr layout.space layout.stack layout.fits
    ((kept 2 (by decide)).trans frame.sp) ?_ ready.output ready.page ready.slot owners stale
  intro i stable
  exact (kept i (by omega)).trans (frame.fixed i stable)

end RegScript.RVPagedMatch
