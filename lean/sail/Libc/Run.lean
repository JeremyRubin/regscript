import Libc.Fetch

/-! Realize every path through the memory routines by instruction fetch,
execution and retirement on the Sail CPU, including the final return. -/
namespace RegScript.RV64.SailProof.Libc

noncomputable section

theorem Path.execute {domain : Nat → Prop} {pc dest : Nat} {s : Cpu}
    {w t : Registers} {m a : RAM} (path : Path domain pc w m dest t a)
    (entry : Ready s w (ptr pc)) (ram : Covers s m domain) :
    ∃ n, Link.AtPC linked domain s n dest t a := by
  induction path generalizing s with
  | @segment n pc w m dest t a pos steps =>
    refine ⟨n, ?_⟩
    refine Link.simulate_section (text := linked) (exit := ⟨address dest, t, a⟩)
      libraryInsn 0 run (fun _ _ _ => rfl) ?_ pos fetch Link.instruction_sound entry ram steps
    intro q regs b stop
    have eq := stop.result
    change (Trace.tail (address q) regs, b) = (Trace.tail (address dest) t, a) at eq
    obtain ⟨trace, rfl⟩ := Prod.mk.inj eq
    obtain ⟨target, rfl⟩ := Trace.tail.inj trace
    rw [target]
  | trans _ _ first last =>
    obtain ⟨_, mid, before, ready, data⟩ := first entry ram
    obtain ⟨_, back, after, endState⟩ := last ready data
    exact ⟨_, back, before.append after, endState⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
