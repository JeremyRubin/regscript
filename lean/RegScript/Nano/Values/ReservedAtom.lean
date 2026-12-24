import RegScript.Nano.Payload.Route
import RegScript.Nano.Mounted.Depth

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe ControlBranch TapeWalk PresentedExecution ReleaseMachine

theorem reservedAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : Host) (h arg : UInt8) (pc len w ifs offset : Nat) (reserved : h=90 ∨ h=91)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [arg])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra)
      (PresentedWalk.arms s 64 RawSpend.cells (workspace extra) (by decide) (PresentedExecution.handlers s RawSpend.cells extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [arg] st) := by
  obtain ⟨size,bytes⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using bytes 0 (by simp)
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ _ _ head (by rcases reserved with rfl|rfl <;> decide),size]
  rcases reserved with rfl|rfl <;> exact .some (framedCode i refs os f st old [])

end RegScript.NanoBase.MountedTrace
