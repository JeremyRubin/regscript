import RegScript.RV.Match.Reenter
import RegScript.RV.Match.LoopMemory
import RegScript.RV.Match.Layout

namespace RegScript.RVPagedMatch
open RV64 RV64.FullFrame RVSlot Zstd
open ZstdMatch (pieceLength)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Recheck the source after a completed fragment. Both the direct
path and a returning visitor reach word 40 with the new position in
RAM and the remaining length in x26. -/
theorem next_request {r s : Registers} {f out base start last pos dist len fuel : Nat}
    {body physical h} {original initial bytes m : RAM}
    (ok : admit body physical = some h) (enough : pos+len ≤ h.size)
    (positive : dist ≠ 0) (window : dist ≤ 16384) (valid : dist ≤ pos)
    (layout : Layout r h f out base start last)
    (ge : 91 ≤ fuel) (frame : CopyFrame r f out len s)
    (offset : s 9 = dist) (more : 0 < len)
    (state : LoopState r h f out base start last pos original initial bytes m)
    (live : available (pageSlot wordRead (schedule h)) pos dist) :
    let run := (execute rv code fuel 40 s).drive m
    CopyRequest r f out len (RVDestination.address (schedule h) base pos)
      (RVDestination.address (schedule h) base (pos-dist)) dist
      (pieceLength pos dist len) run.1 ∧
    ∃ after, RVDestination.post m after (schedule h) out base pos ∧
      run.2 = markUse after last pos dist := by
  have cap := (prefix_bounds ok).2.1
  have present : pos < h.size := by omega
  obtain ⟨table, apart, _⟩ := layout.table ((pos-dist)/2048) (by omega)
  obtain ⟨updated, reads, stores⟩ := loop_memory ok present layout.room layout.separate
    apart state.init state.pointer
  have step := reenter (fuel-91) ok present positive window valid layout.record layout.room
    layout.backing table (by omega) (by omega) frame offset updated.2.2 live
  rw [show fuel-91+91 = fuel by omega] at step
  have drive := reaches_drive step reads
  exact ⟨drive.1, _, updated, drive.2.trans stores⟩

/-- At the last fragment word 207 reloads the original frame even
when the visitor and memcpy changed the link register. -/
theorem finish_match {r s : Registers} {f out base start last pos fuel : Nat}
    {h : Prefix} {original initial bytes m : RAM}
    (layout : Layout r h f out base start last) (ge : 91 ≤ fuel)
    (frame : CopyFrame r f out 0 s)
    (state : LoopState r h f out base start last pos original initial bytes m) :
    let run := (execute rv code fuel 207 s).drive m
    Returned r 1 run.1 ∧ run.2 = m := by
  have step := leave_saved (k := fuel-16) layout.addr layout.space layout.stack layout.fits
    frame.sp frame.fixed frame.flag
  rw [show fuel-16+16 = fuel by omega] at step
  have reads := loads_consistent (mem := original) layout.fits state.saved
  have drive := reaches_drive step reads
  exact ⟨drive.1, drive.2.trans (applyStores_loads ..)⟩

end RegScript.RVPagedMatch
