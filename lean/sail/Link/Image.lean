import Link.Instructions
import Link.Simulate
import RegScript.RV.Segment

/-! Checked linked text and bounded execution at an arbitrary entry. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

structure Image (text : List Nat) : Prop where
  fetch : Fetches text
  fits : address (loadLinked text 0).length < 2^64

def AtPC (text : List Nat) (domain : Nat → Prop) (s : Cpu) (fuel pc : Nat)
    (r : Registers) (m : RAM) :=
  ∃ t, Runs text fuel s t ∧ Ready t r (ptr pc) ∧ Covers t m domain

theorem Image.segment {text : List Nat} {s : Cpu} {r v : Registers} {m after : RAM}
    {domain : Nat → Prop} {pc dest fuel : Nat} (image : Image text) (positive : 0 < fuel)
    (entry : Ready s r (ptr pc)) (ram : Covers s m domain)
    (path : Reaches domain (runSegment (loadLinked text 0) rv fuel pc r) m ⟨dest, v, after⟩) :
    Simulates text fuel s domain ⟨dest, v, after⟩ := by
  refine simulate_steps (text := text) (exit := ⟨dest, v, after⟩)
    (runSegment (loadLinked text 0) rv) (fun _ _ _ => rfl) ?_ positive image.fetch
    instruction_sound image.fits entry ram path
  intro q regs a stop
  have eq := stop.result
  change (Trace.tail (address q) regs, a) = (Trace.tail dest v, after) at eq
  obtain ⟨trace, rfl⟩ := Prod.mk.inj eq
  obtain ⟨target, rfl⟩ := Trace.tail.inj trace
  rw [target]

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu}
  {r v : Registers} {m a : RAM} {pc dest fuel k : Nat}

theorem AtPC.weaken (first : AtPC text domain s fuel pc r m) (extra : Nat) :
    AtPC text domain s (extra+fuel) pc r m := by
  obtain ⟨t, steps, state⟩ := first
  exact ⟨t, steps.weaken extra, state⟩

theorem AtPC.then_segment (first : AtPC text domain s fuel pc r m)
    (image : Image text) (pos : 0 < k)
    (path : Reaches domain (runSegment (loadLinked text 0) rv k pc r) m ⟨address dest, v, a⟩) :
    AtPC text domain s (fuel+k) dest v a := by
  obtain ⟨t, steps, entry, ram⟩ := first
  obtain ⟨u, more, done⟩ := image.segment pos entry ram path
  exact ⟨u, steps.append more, done⟩

theorem AtPC.then_tail (first : AtPC text domain s fuel pc r m)
    (image : Image text) (pos : 0 < k)
    (step : runSegment (loadLinked text 0) rv k pc r = .tail (address dest) v) :
    AtPC text domain s (fuel+k) dest v m := by
  apply first.then_segment image pos
  rw [step]
  exact ⟨trivial, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
