import Link.Leaf
import VerifierChecks

/-! Every instruction fetched from the linked production image is
accounted for at the actual Sail CPU and relocated program counter. -/
namespace RegScript.RV64.SailProof

open LeanRV64D.Defs LeanRV64D.Functions Verifier

noncomputable section

theorem WordsChecked.image {ws : List Nat} (wordsOk : WordsChecked 0 ws)
    (fits : address ws.length < 2^64) : Link.Image (ws.flatMap little) := by
  rw [← Verifier.size ws 0] at fits
  refine ⟨?_, fits⟩
  intro s r pc i entry atPC
  obtain ⟨w, word, enc, dec⟩ := wordsOk.lookup (n := pc) atPC
  rw [Nat.zero_add] at enc dec
  have bound := (List.getElem?_eq_some_iff.mp atPC).choose
  cases eq : toSail pc i with
  | none => simp [eq] at dec
  | some op =>
    simp only [eq] at dec
    exact ⟨op, rfl, pc, w, by unfold address at *; omega, read_of_get entry.here, atPC,
      eq, word, enc.at_state entry.toProfile eq, fun rest => dec s rest entry.toProfile⟩

theorem verifier_image : Link.Image text :=
  (show WordsChecked 0 words from checked.flatten).image (by rw [word_count]; decide)

/-- Follow the production bytes from any instruction through retirement
of the final indirect jump. The only run-specific inputs are the linked
model's exit and RAM coverage for the loads taken on that path. -/
theorem verifier_runs {s : Cpu} {r : Registers} {m : RAM} {domain : Nat → Prop}
    {pc fuel : Nat} {exit : Link.Exit}
    (entry : Ready s r (ptr pc)) (ram : Covers s m domain)
    (backed : Link.Backed domain (execute rv code fuel pc r) m)
    (finish : (execute rv code fuel pc r).drive m = (.tail exit.target exit.regs, exit.ram)) :
    Link.Simulates text fuel s domain exit := by
  exact Link.simulate (text := text) verifier_image.fetch Link.instruction_sound
    verifier_image.fits entry ram ⟨backed, finish⟩

theorem verifier_return {s : Cpu} {r caller : Registers} {m final : RAM} {domain : Nat → Prop}
    {pc fuel value : Nat}
    (entry : Ready s r (ptr pc)) (ram : Covers s m domain)
    (backed : Link.Backed domain (execute rv code fuel pc r) m)
    (done : Returned caller value ((execute rv code fuel pc r).drive m).1)
    (memory : ((execute rv code fuel pc r).drive m).2 = final) :
    ∃ t regs, Link.Runs text fuel s t ∧ Ready t regs (BitVec.ofNat 64 (caller 1)) ∧
      Preserved caller regs ∧ regs 10 = value ∧ Covers t final domain := by
  have exit : ∃ regs, (execute rv code fuel pc r).drive m =
      (.tail (caller 1) regs, final) ∧ regs 10 = value ∧ Preserved caller regs := by
    generalize (execute rv code fuel pc r).drive m = result at *
    obtain ⟨trace, _⟩ := result
    cases trace <;> try contradiction
    exact ⟨_, Prod.ext (congrArg (fun dest => Trace.tail dest _) done.1) memory, done.2⟩
  obtain ⟨regs, result, ok, keep⟩ := exit
  obtain ⟨t, steps, ready, cover⟩ := verifier_runs (exit := ⟨caller 1, regs, final⟩)
    entry ram backed result
  exact ⟨t, regs, steps, ready, keep, ok, cover⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
