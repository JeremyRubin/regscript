import RegScript.Nano.Control.TapeField
import RegScript.Nano.Control.TapeInvocation

namespace RegScript.NanoBase.TapeCall
open ReleaseControl ProgramTokens ControlBranch TapeWalk TapeInvocation

/-- All three headers share the record decoder. Only RESTORE is
forbidden inside another routine. -/
theorem select (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m) (h : UInt8)
    (physical : CandidateProbe.octet f (p.bytes pc)=h)
    (kind : h=92 ∨ h=93 ∨ h=94) :
    eval (atom p a defs call pc w refs ifs) f = eval (a.invoke h pc w (call refs ifs)) f := by
  rw [atom,selectWord _ _ _ _ _ (congrArg UInt8.toNat physical) (by have := h.toNat_lt;omega)]
  rcases kind with rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
end RegScript.NanoBase.TapeCall
