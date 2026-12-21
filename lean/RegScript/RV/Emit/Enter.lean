import RegScript.RV.Emit.State
import RegScript.RV.Emit.Loop
import RegScript.RV.Match.Memory

namespace RegScript.RVEmitLiterals
open RV64 RV64.FullFrame RVSlot Zstd

set_option maxRecDepth 16384

variable {h : Prefix} {sp out lit base start visitor ctx last left : Nat}
  {initial m : RAM} {old : ByteArray} {ss : List LiteralSource.Segment}

/-- The caller's save area is disjoint from the output, the schedule,
the page buffer and all live literal sources, even for an empty request. -/
theorem PageState.save {header : Nat} (r : Registers) (layout : Paging h sp out lit base start)
    (state : PageState h sp out lit base start header visitor ctx last left initial old ss m) :
    PageState h sp out lit base start header visitor ctx last left initial old ss
      (savedRam r sp m) := by
  have output := layout.output
  have tape := layout.tape.1
  have buffer := layout.buffer.1
  exact ⟨RVPagedMatch.saved_initial r (by omega) (Or.symm tape) state.init,
    state.fields.same (fun p _ _ => saves_outside r sp m p (by omega)),
    state.history.same (fun i _ => saves_outside r sp m (base+i) (by omega)),
    state.input.same layout.stable (fun p away _ => saves_outside r sp m p away)⟩

/-- A nonempty request with a non-null schedule takes the paged path.
Word 41 begins the first lookup with the original logical page state. -/
theorem PageState.enter {r : Registers} {n : Nat} (k : Nat)
    (layout : Paging h sp out lit base start)
    (state : PageState h sp out lit base start (r 10) visitor ctx last left initial old ss m)
    (stack : Stack r sp) (output : r 11 = out) (literals : r 12 = lit)
    (length : r 13 = n) (positive : 0 < n) :
    ∃ s, (linked emitLiteralsBytes (k+30) r).drive m =
        (execute rv code k 41 s).drive (savedRam r sp m) ∧
      Loop r sp out lit n s ∧
      PageState h sp out lit base start (r 10) visitor ctx last left initial old ss
        (savedRam r sp m) := by
  have entry : Entry r m sp out lit n start :=
    ⟨stack, output, literals, length, positive, by have := layout.record; omega,
      by have := layout.output; omega, state.init.pointer⟩
  obtain ⟨s, run, loop⟩ := entry.paged k layout.paged
  exact ⟨s, run, loop, state.save r layout⟩

end RegScript.RVEmitLiterals
