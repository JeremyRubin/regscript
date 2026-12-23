import RegScript.Nano.Control.TapeField
import RegScript.Nano.Control.TapeInvocation

namespace RegScript.NanoBase.TapeCall
open ReleaseControl ProgramTokens ControlBranch TapeWalk TapeInvocation

/-- The raw dispatcher consumes the very same canonical ID as the
scanner and invokes its callee on the full incoming register file. -/
theorem select (d : Directory) (program wire : Bytes) (p : Pins n m) (a : Arms m) (call : Call m)
    (pc len loops width id : Nat) (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m)
    (room : d.routines.length≤255) (input : (program.drop pc).take len=92::wire)
    (token : source d false program pc len loops=.atom width (.call id))
    (physical : ∀ i (h : i<(92::wire).length),
      CandidateProbe.octet f (p.bytes (pc+i))=(92::wire)[i])
    : eval (atom p a false call pc width refs ifs) f=eval (call refs ifs id) f := by
  simp only [source,input,CompiledScan.read_eq,Scanner.frame_eq] at token
  cases wire with
  | nil => cases token
  | cons v rest =>
    by_cases valid : v.toNat < d.routines.length
    · simp [ReleaseControl.frame,guard,valid,ProgramTokens.token] at token
      obtain ⟨rfl,rfl⟩ := token
      have first : readWord f (p.bytes pc)=92 := congrArg UInt8.toNat (physical 0 (by simp))
      have routine : readWord f (p.bytes (pc+1))=v.toNat := congrArg UInt8.toNat (physical 1 (by simp))
      rw [atom,selectWord _ _ _ _ _ first (by decide)]
      simp only [show (92:Nat)≠93 by decide,if_false,if_true,Bool.false_eq_true]
      exact selectWord _ _ _ _ _ routine (by omega)
    · simp [ReleaseControl.frame,guard,valid,failure,ProgramTokens.token] at token

end RegScript.NanoBase.TapeCall
