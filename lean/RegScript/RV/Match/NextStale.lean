import RegScript.RV.Match.Evicted
import RegScript.RV.Match.StaleMemory

namespace RegScript.RVPagedMatch
open RV64 RVSlot Zstd

set_option maxRecDepth 8192

/-- A failed lookup returns directly from the loop and leaves the
completed cursor intact. -/
theorem next_stale {r s : Registers} {f out base start last pos dist len fuel : Nat}
    {body physical h} {original initial bytes m : RAM}
    (ok : admit body physical = some h) (present : pos < h.size) (valid : dist ≤ pos)
    (layout : Layout r h f out base start last)
    (ge : 91 ≤ fuel) (frame : CopyFrame r f out len s) (offset : s 9 = dist)
    (state : LoopState r h f out base start last pos original initial bytes m)
    (stale : ¬available (pageSlot wordRead (schedule h)) pos dist) :
    let run := (execute rv code fuel 40 s).drive m
    Returned r 0 run.1 ∧ readLE run.2 4 (out+8) = pos ∧
      RVDestination.post m run.2 (schedule h) out base pos := by
  obtain ⟨updated, reads, stores, cursor⟩ := stale_memory (dist := dist) ok present layout state
  have step := reenter_stale (fuel-71) ok present valid layout frame offset updated.2.2 stale
  rw [show fuel-71+71 = fuel by omega] at step
  have drive := reaches_drive step reads
  have effect := drive.2.trans stores
  exact ⟨drive.1, effect.symm ▸ cursor, effect.symm ▸ updated⟩

end RegScript.RVPagedMatch
