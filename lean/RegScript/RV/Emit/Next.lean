import RegScript.RV.Copy.Next
import RegScript.RV.Emit.Rename

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (NextState nextAvail nextMem)

set_option maxRecDepth 8192

/-- The continuation stores the new availability at word 244 or 95. -/
private theorem store_step (p : Bool) :
    RVCopyLiterals.StoresNext (Site.groupExit (trailerSite p)) := by
  intro s k
  rw [trailerRegion_emit]
  cases p <;> rfl

def trailerWrites (p : Bool) : List Nat := if p then [13,14,15] else [5,16,17]

variable {s : Registers} {m : RAM} {lit stream pending count avail segment left bits : Nat}

/-- The paged trailer swaps temporaries x6 and x7. The four registers
used by the incoming stream state retain the same physical locations. -/
private theorem trailer (p : Bool)
    (state : NextState (Site.project (groupSite p) s) m lit stream pending count
      avail segment left bits) :
    NextState (Site.project (trailerSite p) s) m lit stream pending count avail segment left bits :=
  by cases p <;> exact { state with }

private theorem unchanged {p : Bool} {t : Registers}
    (keep : ∀ i, i ∉ [5,6,7] → t i = Site.project (trailerSite p) s i) :
    ∀ i, i ∉ trailerWrites p → Site.restore (trailerSite p) t i = s i := by
  intro i stable
  have mapped : ∀ j ∈ [5,6,7], Site.reg (trailerSite p) j ∈ trailerWrites p := by
    cases p <;> decide +kernel
  have fixed : Site.inverse (trailerSite p) i ∉ [5,6,7] :=
    fun written => stable (Site.reg_inverse (trailerSite p) i ▸ mapped _ written)
  rw [Site.restore, keep _ fixed, Site.project, Site.reg_inverse]

theorem drive_trailer (p : Bool) (k : Nat)
    (state : NextState (Site.project (groupSite p) s) m lit stream pending count
      avail segment left bits)
    (ok : avail ≠ 0 ∨ bits = 0) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+13) (Site.place (trailerSite p) 141) s).drive m =
        (execute rv code j (Site.place (trailerSite p) 52) t).drive
          (nextMem m lit stream avail segment left) ∧
      t (if p then 14 else 5) = nextAvail avail segment left ∧
      ∀ i, i ∉ trailerWrites p → t i = s i := by
  obtain ⟨j, t, fuel, run, ready, keep⟩ :=
    RVCopyLiterals.drive_latch (Site.groupExit (trailerSite p)) (store_step p)
      k (trailer p state) ok
  simp only [trailerRegion_emit, Site.groupExit, Site.restore_project] at run
  refine ⟨j, Site.restore (trailerSite p) t, fuel, run, ?_, unchanged keep⟩
  cases p <;> exact ready

theorem drive_trailer_leftover (p : Bool) (k : Nat)
    (state : NextState (Site.project (groupSite p) s) m lit stream pending count
      avail segment left bits)
    (empty : avail = 0) (extra : bits ≠ 0) :
    ∃ t, (execute rv code (k+4) (Site.place (trailerSite p) 141) s).drive m =
        (execute rv code k 347 t).drive m ∧
      ∀ i, i ∉ trailerWrites p → t i = s i := by
  obtain ⟨t, run, keep⟩ :=
    RVCopyLiterals.drive_overrun (Site.groupExit (trailerSite p)) k (trailer p state) empty extra
  simp only [trailerRegion_emit, Site.groupExit, Site.restore_project] at run
  exact ⟨Site.restore (trailerSite p) t, run,
    unchanged fun i h => keep i (by simp at h; simp; omega)⟩

/-- The contiguous emitter advances to the next stream exactly at a
clean boundary. Both successful paths join the request loop at word 245. -/
theorem drive_next (k : Nat)
    (state : NextState (Site.project .contiguous s) m lit stream pending count
      avail segment left bits)
    (ok : avail ≠ 0 ∨ bits = 0) :
    ∃ j t, k ≤ j ∧ (execute rv code (k+13) 335 s).drive m =
        (execute rv code j 245 t).drive (nextMem m lit stream avail segment left) ∧
      t 5 = nextAvail avail segment left ∧ ∀ i, i ∉ [5,16,17] → t i = s i :=
  drive_trailer false k state ok

/-- Leftover bits take the failure branch without advancing the stream. -/
theorem drive_leftover (k : Nat)
    (state : NextState (Site.project .contiguous s) m lit stream pending count
      avail segment left bits)
    (empty : avail = 0) (extra : bits ≠ 0) :
    ∃ t, (execute rv code (k+4) 335 s).drive m = (execute rv code k 347 t).drive m ∧
      ∀ i, i ∉ [5,16,17] → t i = s i :=
  drive_trailer_leftover false k state empty extra

end RegScript.RVEmitLiterals
