import RegScript.RV.Emit.Fragment
import RegScript.RV.Emit.Exit
import RegScript.RV.Emit.Stop

namespace RegScript.RVEmitLiterals
open RV64 Zstd
open RVCopyLiterals (Host)
open RVPagedMatch (pageData reported reported_empty)

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

/-- A fragment of length n takes at most 67 + 174*n instructions
before the two-instruction latch. At least one byte is consumed per
iteration. Reserve 20 instructions for the longer exit path. -/
theorem drive_pages {r s : Registers} {m initial original : RAM} {host : Host} {visit : Visitor}
    {visitor ctx last sp out lit base start pending left fuel resumeFuel calls : Nat}
    {body physical h} {old : ByteArray} {ss : List LiteralSource.Segment}
    (ok : admit body physical = some h) (valid : Valid host visit (r 1) visitor)
    (layout : Paging h sp out lit base start) (stack : Stack r sp)
    (state : PageState h sp out lit base start (r 10) visitor ctx last left initial old ss m)
    (saved : Saved r sp original m) (loop : Loop r sp out lit pending s)
    (more : 0 < pending) (enough : pending ≤ left) (small : left < 2^31)
    (fits : old.size+pending ≤ h.size)
    (time : 20+243*pending ≤ fuel) (reserve : 20+243*pending ≤ resumeFuel)
    (budget : 2*pending+1 ≤ calls) :
    ∃ regs after, ∃ emitted : ByteArray, service host visit (r 1) visitor resumeFuel calls
        ((execute rv code fuel 41 s).drive m) = some (regs, after,
          (reported visitor h.size old.size emitted.size).map (pageData ctx h.size (memory emitted.data))) ∧
      Preserved r regs ∧ Unchanged out lit base (min h.size 131072) m after ∧
      readLE after 4 (out+8) = emitted.size ∧
      old.size ≤ emitted.size ∧ emitted.size ≤ old.size+pending ∧
      (∀ i < old.size, memory emitted.data i = memory old.data i) ∧
      match LiteralSource.copy old pending ss with
      | none => regs 10 = 0 ∧ Stopped old pending ss emitted
      | some (output, rest) => regs 10 = 1 ∧ emitted = output ∧ output.size = old.size+pending ∧
        PageState h sp out lit base start (r 10) visitor ctx last (left-pending) initial output rest after := by
  induction pending using Nat.strongRecOn generalizing s m left old ss fuel calls with
  | ind pending ih =>
    let n := min pending (2048-old.size%2048)
    have pos : 0 < n := by unfold n; omega
    have inside : old.size%2048+n ≤ 2048 := by unfold n; omega
    have le : n ≤ pending := Nat.min_le_left ..
    obtain ⟨t, k, j, a, ge, remaining, carry, length, unchanged, result⟩ :=
      drive_fragment (fuel := fuel) (calls := calls) (resumeFuel := resumeFuel)
        ok valid layout state loop more enough small fits (by omega) (by omega) (by omega)
    have saved' := unchanged.saved layout saved
    cases step : LiteralSource.copy old n ss with
    | none =>
      rw [step] at result
      obtain ⟨cursor, fail⟩ := result
      obtain ⟨regs, exit, status, keep⟩ :=
        service_reject (host := host) (visit := visit) (visitor := visitor)
          k j resumeFuel stack carry.frame saved' (by omega) (by omega)
      refine ⟨regs, a, old, ?_, keep, unchanged, cursor, Nat.le_refl _, by omega, fun _ _ => rfl, ?_⟩
      · rw [fail, exit, reported_empty, List.map_nil]
      · rw [copy_split old le ss, step]
        exact ⟨status, Stopped.first more step⟩
    | some pair =>
      obtain ⟨middle, rest⟩ := pair
      rw [step] at result
      obtain ⟨size, prior, next, advance⟩ := result
      by_cases lastPiece : n = pending
      · obtain ⟨regs, exit, status, keep⟩ :=
          service_done (host := host) (visit := visit) (visitor := visitor)
            k j resumeFuel carry stack (length.trans lastPiece) saved' (by omega) (by omega)
        refine ⟨regs, a, middle, ?_, keep, unchanged, next.init.position, by omega, by omega, prior, ?_⟩
        · have log := delivery_append (visitor := visitor) (ctx := ctx) (middle := memory middle.data)
            (final := memory middle.data) pos inside (Nat.le_refl _) (by omega : old.size+n ≤ h.size)
            (fun _ _ => rfl)
          rw [reported_empty, List.map_nil] at log
          rw [advance, exit, Option.map_some, prepend, size, log]
        · rw [← lastPiece, step]
          exact ⟨status, rfl, size, next⟩
      have less : n < pending := by omega
      have boundary : middle.size%2048 = 0 := by unfold n at less; omega
      obtain ⟨u, latch, again⟩ := carry.more (k-2) length less (by omega)
      rw [show k-2+2 = k by omega] at latch
      obtain ⟨regs, after, emitted, run, keep, same, cursor, progress, limit, previous, answer⟩ :=
        ih (pending-n) (by omega) (fuel := k-2) (calls := j) next saved' again
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨regs, after, emitted, ?_, keep, unchanged.trans same, cursor, by omega, by omega,
        fun i hi => (previous i (by omega)).trans (prior i hi), ?_⟩
      · have log := delivery_append (visitor := visitor) (ctx := ctx)
          (middle := memory middle.data) (final := memory emitted.data)
          pos inside (by omega : old.size+n ≤ emitted.size) (by omega : emitted.size ≤ h.size)
          (fun i hi => (previous i (by omega)).symm)
        rw [advance, latch, run, Option.map_some, prepend, size, log]
      · rw [copy_split old le ss, step, Option.bind_some]
        cases suffix : LiteralSource.copy middle (pending-n) rest with
        | none =>
          rw [suffix] at answer
          exact ⟨answer.1, Stopped.prepend step size boundary less progress answer.2⟩
        | some pair =>
          obtain ⟨output, tail⟩ := pair
          rw [suffix] at answer
          obtain ⟨status, eq, endPos, final⟩ := answer
          rw [show left-n-(pending-n) = left-pending by omega] at final
          exact ⟨status, eq, by omega, final⟩

end RegScript.RVEmitLiterals
