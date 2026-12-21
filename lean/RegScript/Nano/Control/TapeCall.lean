import RegScript.Nano.Control.TapeField
import RegScript.Nano.Control.TapeInvocation

namespace RegScript.NanoBase.TapeCall
open ReleaseControl ProgramTokens ControlBranch TapeWalk TapeInvocation

/-- The raw dispatcher consumes the very same canonical ID as the
scanner and invokes its callee on the full incoming register file. -/
theorem select (d : Directory) (program wire : Bytes) (p : Pins n m) (a : Arms m) (call : Call m)
    (pc len loops width id : Nat) (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m)
    (room : d.routines.length≤255) (input : (program.drop pc).take len=176::63::wire)
    (token : source d false program pc len loops=.atom width (.call id))
    (physical : ∀ i (h : i<(176::63::wire).length),
      CandidateProbe.octet f (p.bytes (pc+i))=(176::63::wire)[i])
    : eval (atom p a false call pc width refs ifs) f=eval (call refs ifs id) f := by
  simp only [source,input,CompiledScan.read_eq,Scanner.frame_eq] at token
  rw [←CallFrame.read_eq _ _ _ _ _ (by decide),CallFrame.read_operands] at token
  simp only [Bool.not_false,true_and,guard,if_true,pure,bind,Option.bind_some] at token
  cases parsed : ReleaseBatch.u32 wire with
  | none => simp [parsed,ProgramTokens.token] at token
  | some pair =>
    obtain ⟨v,rest⟩ := pair
    by_cases valid : v<d.routines.length
    · simp [parsed,valid,ProgramTokens.token] at token
      obtain ⟨rfl,rfl⟩ := token
      have shorter := (ReleaseBatch.u32_suffix parsed).length_le
      have first : readWord f (p.bytes pc)=176 := by
        have h := physical 0 (by simp)
        change CandidateProbe.octet f (p.bytes pc)=176 at h
        exact congrArg UInt8.toNat h
      have kind : readWord f (p.bytes (pc+1))=63 := by
        exact congrArg UInt8.toNat (physical 1 (by simp))
      rw [atom,selectWord _ _ _ _ _ first (by decide)]
      simp only [show 176/16=11 by decide,if_true]
      rw [selectWord _ _ _ _ _ kind (by decide)]
      simp only [show (63:Nat)≠62 by decide,if_false,if_true,Bool.false_eq_true]
      have extent : 1+(wire.length+1)-rest.length=wire.length-rest.length+2 := by omega
      rw [extent]
      simp only [Nat.add_sub_cancel]
      rw [TapeField.select _ wire rest v 254 _ _ _ parsed (by omega) (Nat.le_refl _) (by omega)]
      · simp
      · intro i hi
        rw [show pc+2+i=pc+(i+2) by omega]
        exact physical (i+2) (by simp;omega)
    · simp [parsed,valid,failure,ProgramTokens.token] at token

end RegScript.NanoBase.TapeCall
