import RegScript.RV.Emit.Paged
import RegScript.RV.Emit.MatchState

namespace RegScript.RVEmitLiterals
open RV64 RVSlot Zstd
open RVCopyLiterals (Host)
open RVPagedMatch (Delivery frontier stream_append)

set_option maxRecDepth 16384

/-- The paged branch in compressed_block skips the literal call entirely
when length is zero. Hand the actual RAM and the completed page stream
to the match in either case. -/
theorem drive_before_match {r : Registers} {m initial : RAM} {host : Host} {visit : Visitor}
    {visitor ctx last sp out lit base start n left : Nat}
    {body physical h} {old middle : ByteArray} {ss rest : List LiteralSource.Segment}
    (ok : admit body physical = some h) (valid : Valid host visit (r 1) visitor)
    (layout : Paging h sp out lit base start) (stack : Stack r sp)
    (state : PageState h sp out lit base start (r 10) visitor ctx last left initial old ss m)
    (output : r 11 = out) (literals : r 12 = lit) (length : r 13 = n)
    (enough : n ≤ left) (small : left < 2^31) (fits : old.size+n ≤ h.size)
    (copied : LiteralSource.copy old n ss = some (middle, rest)) :
    let fuel := 20+243*n
    let slot := Native.slotAt (schedule h)
    ∃ ram pages, (if n = 0 then ram = m ∧ pages = [] else
        ∃ regs, service host visit (r 1) visitor fuel (2*n+1)
          ((linked emitLiteralsBytes (fuel+30) r).drive m) = some (regs, ram, pages) ∧
          regs 10 = 1 ∧ Preserved r regs) ∧
      middle.size = old.size+n ∧
      PageState h sp out lit base start (r 10) visitor ctx last (left-n) initial middle rest ram ∧
      (visitor ≠ 0 →
        Physical.observed slot initial (memory old.data) (frontier h.size old.size) ++
          pages.flatMap Delivery.bytes =
        Physical.observed slot initial (memory middle.data) (frontier h.size middle.size)) := by
  intro fuel slot
  by_cases zero : n = 0
  · subst zero
    obtain ⟨next, idle, loaded⟩ := state.input.idle old
    rw [idle] at copied
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj copied)
    exact ⟨m, [], by simp, rfl, { state with input := loaded }, by simp⟩
  obtain ⟨regs, ram, emitted, run, keep, _, _, progress, bound, prior, result⟩ :=
    drive_paged ok valid layout stack state output literals length enough small fits
  rw [copied] at result
  obtain ⟨success, rfl, size, next⟩ := result
  refine ⟨ram, (RVPagedMatch.reported visitor h.size old.size emitted.size).map
    (RVPagedMatch.pageData ctx h.size (memory emitted.data)), ?_, size, next, ?_⟩
  · rw [if_neg zero]
    exact ⟨regs, run, success, keep⟩
  exact fun enabled => stream_append _ _ _ _ enabled progress (by omega) fun i hi => (prior i hi).symm

end RegScript.RVEmitLiterals
