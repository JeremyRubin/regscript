import RegScript.RV.Emit.Coded
import RegScript.RV.Emit.Service

namespace RegScript.RVEmitLiterals
open RV64
open RVCopyLiterals (Host)

set_option maxRecDepth 16384

variable {host : Host} {visit : Visitor} {visitor : Nat}
  {r s : Registers} {sp : Nat} {original m : RAM}

/-- The caller's return consumes one transfer and adds no page to
the log. No host or visitor code runs on this branch. -/
theorem service_return {run : Trace × RAM} {value : Nat} (calls resumeFuel : Nat)
    (budget : 1 ≤ calls) (returned : Returned r value run.1) (memory : run.2 = m) :
    ∃ regs, service host visit (r 1) visitor resumeFuel calls run = some (regs, m, []) ∧
      regs 10 = value ∧ Preserved r regs := by
  obtain ⟨trace, ram⟩ := run
  cases trace <;> try contradiction
  obtain ⟨rfl, result⟩ := returned
  cases calls with
  | zero => omega
  | succ calls =>
    rw [service, if_pos rfl]
    exact ⟨_, by rw [show ram = m from memory], result⟩

/-- The last piece takes the success epilogue at word 376. -/
theorem service_done {out lit remaining : Nat} (fuel calls resumeFuel : Nat)
    (loop : Loop r sp out lit remaining s) (stack : Stack r sp)
    (last : s 20 = remaining) (saved : Saved r sp original m)
    (budget : 1 ≤ calls) (time : 20 ≤ fuel) :
    ∃ regs, service host visit (r 1) visitor resumeFuel calls
        ((execute rv code fuel 39 s).drive m) = some (regs, m, []) ∧
      regs 10 = 1 ∧ Preserved r regs := by
  obtain ⟨returned, memory⟩ := loop.done (fuel-20) stack last saved
  rw [show fuel-20+20 = fuel by omega] at returned memory
  exact service_return calls resumeFuel budget returned memory

/-- A stream error reaches the caller with the bytes and cursor state
that existed when the decoder branched to word 347. -/
theorem service_reject (fuel calls resumeFuel : Nat) (stack : Stack r sp)
    (frame : Frame r sp s) (saved : Saved r sp original m)
    (budget : 1 ≤ calls) (time : 18 ≤ fuel) :
    ∃ regs, service host visit (r 1) visitor resumeFuel calls
        ((execute rv code fuel 347 s).drive m) = some (regs, m, []) ∧
      regs 10 = 0 ∧ Preserved r regs := by
  obtain ⟨returned, memory⟩ := drive_reject (fuel-18) stack frame saved
  rw [show fuel-18+18 = fuel by omega] at returned memory
  exact service_return calls resumeFuel budget returned memory

end RegScript.RVEmitLiterals
