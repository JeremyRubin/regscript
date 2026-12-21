import RegScript.RV.Emit.Next

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (NextState nextAvail nextMem)

variable {s : Registers} {m : RAM} {lit stream pending count avail segment left bits : Nat}

/-- The paged emitter advances to the next stream exactly at a
clean boundary. Both successful paths join the request loop at word 96. -/
theorem drive_paged_next (k : Nat)
    (state : NextState (Site.project .paged s) m lit stream pending count avail segment left bits)
    (ok : avail ≠ 0 ∨ bits = 0) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+13) 184 s).drive m =
        (execute rv code j 96 t).drive (nextMem m lit stream avail segment left) ∧
      t 14 = nextAvail avail segment left ∧ ∀ i, i ∉ [13,14,15] → t i = s i :=
  drive_trailer true k state ok

/-- Leftover bits take the failure branch without advancing the stream. -/
theorem drive_paged_leftover (k : Nat)
    (state : NextState (Site.project .paged s) m lit stream pending count avail segment left bits)
    (empty : avail = 0) (extra : bits ≠ 0) :
    ∃ t, (execute rv code (k+4) 184 s).drive m = (execute rv code k 347 t).drive m ∧
      ∀ i, i ∉ [13,14,15] → t i = s i :=
  drive_trailer_leftover true k state empty extra

end RegScript.RVEmitLiterals
