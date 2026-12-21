import RegScript.Nano.Payload.Route
import RegScript.Nano.Mounted.Depth

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe ControlBranch TapeWalk PresentedExecution ReleaseMachine

theorem reservedAtom (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : Host) (h arg : UInt8) (high : Bool) (pc len w ifs offset : Nat) (family : h.toNat/16=11)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [if high then 31 else 30,arg])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra)
      (PresentedWalk.arms s 64 RawSpend.cells (workspace extra) (by decide) (PresentedExecution.handlers s RawSpend.cells extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [if high then 31 else 30,arg] st) := by
  let k := if high then WalkPayload.Kind.reserved2 else WalkPayload.Kind.reserved1
  let p := PresentedExecution.ports s RawSpend.cells extra
  obtain ⟨size,bytes⟩ := ordinaryPins i refs os f st old tok
  have three : w=3 := size
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using bytes 0 (by simp)
  have byte : octet f ((ports s extra).bytes (pc+1))=k.code :=
    (bytes 1 (by simp)).trans (by cases high <;> rfl)
  rw [WalkPayload.route s _ extra ops k h defs call pc w refs ifs f family head byte,three]
  delta WalkPayload.plan
  simp only [family]
  have select (pins : Fin 8 → Fin _) (next : Nat → Plan _) (v : octet f pins=k.code) :
      eval (.word pins 255 next) f=eval (next k.code.toNat) f := by
    change (if (octet f pins).toNat≤255 then eval (next (octet f pins).toNat) f else none)=_
    rw [v,if_pos (by have := k.code.toNat_lt;omega)]
  erw [select _ _ byte]
  have policy_ : ReleaseMachine.execute host os offset h=policy host os offset (h.toNat%16) := by
    unfold ReleaseMachine.execute
    change (if h.toNat / 16 = 11 then _ else _) = _
    rw [if_pos family]
  rw [ReleaseMachine.ordinary,policy_]
  cases high <;> exact .some (framedCode i refs os f st old [])

end RegScript.NanoBase.MountedTrace
