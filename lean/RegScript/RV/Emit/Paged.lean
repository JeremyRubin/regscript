import RegScript.RV.Emit.Pages
import RegScript.RV.Emit.Enter
import RegScript.RV.Emit.Idle

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Host)
open RVPagedMatch (pageData reported reported_empty)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

/-- Execute the linked paged emitter for an arbitrary request, including
a zero request. All observed pages come from the completed logical
prefix. After a failure the current slot can contain tentative writes. -/
theorem drive_paged {r : Registers} {m initial : RAM} {host : Host} {visit : Visitor}
    {visitor ctx last sp out lit base start n left : Nat}
    {body physical h} {old : ByteArray} {ss : List LiteralSource.Segment}
    (ok : admit body physical = some h) (valid : Valid host visit (r 1) visitor)
    (layout : Paging h sp out lit base start) (stack : Stack r sp)
    (state : PageState h sp out lit base start (r 10) visitor ctx last left initial old ss m)
    (output : r 11 = out) (literals : r 12 = lit) (length : r 13 = n)
    (enough : n ≤ left) (small : left < 2^31) (fits : old.size+n ≤ h.size) :
    let fuel := 20+243*n
    ∃ regs after, ∃ emitted : ByteArray,
      service host visit (r 1) visitor fuel (2*n+1)
          ((linked emitLiteralsBytes (fuel+30) r).drive m) = some (regs, after,
            (reported visitor h.size old.size emitted.size).map (pageData ctx h.size (memory emitted.data))) ∧
      Preserved r regs ∧ Unchanged out lit base (min h.size 131072) (savedRam r sp m) after ∧
      readLE after 4 (out+8) = emitted.size ∧
      old.size ≤ emitted.size ∧ emitted.size ≤ old.size+n ∧
      (∀ i < old.size, memory emitted.data i = memory old.data i) ∧
      match LiteralSource.copy old n ss with
      | none => regs 10 = 0 ∧ Stopped old n ss emitted
      | some (result, rest) => regs 10 = 1 ∧ emitted = result ∧ result.size = old.size+n ∧
        PageState h sp out lit base start (r 10) visitor ctx last (left-n) initial result rest after := by
  intro fuel
  by_cases zero : n = 0
  · subst zero
    obtain ⟨returned, memory⟩ := drive_empty m 18 stack length
    obtain ⟨regs, exit, result, keep⟩ :=
      service_return (host := host) (visit := visit) (visitor := visitor)
        1 fuel (by decide) returned memory
    have current := state.save r layout
    obtain ⟨rest, spec, loaded⟩ := current.input.idle old
    refine ⟨regs, savedRam r sp m, old, ?_, keep, fun _ _ _ _ => rfl, current.init.position,
      Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, ?_⟩
    · rw [reported_empty, List.map_nil]
      exact exit
    · rw [spec]
      exact ⟨result, rfl, rfl, { current with input := loaded }⟩
  have more : 0 < n := by omega
  obtain ⟨s, start', loop, current⟩ :=
    state.enter fuel layout stack output literals length more
  rw [start']
  exact drive_pages (fuel := fuel) (resumeFuel := fuel) (calls := 2*n+1) ok valid layout stack
    current (original := m) (fun _ _ _ => rfl) loop more enough small fits
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

end RegScript.RVEmitLiterals
