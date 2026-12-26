import Libc.Words
import Link.Memory

/-! Segments within the memory library. The word indices use the same
origin as the verifier. The allocation imports are outside this code. -/
namespace RegScript.RV64.SailProof.Libc

noncomputable section

def libraryInsn (pc : Nat) : Option Insn :=
  if pc < 49152 ∨ (49156 ≤ pc ∧ pc < 49160) then none
  else words[pc-49152]?.map (decodeLinked pc)

/-- Stop at a return, even when it goes back into the verifier. -/
def run : Nat → Nat → Registers → Trace
  | 0, pc, r => .tail (address pc) r
  | n+1, pc, r =>
    match libraryInsn pc with
    | none => .fault
    | some i => linkedStep rv 0 i pc r (run n)

inductive Path (domain : Nat → Prop) :
    Nat → Registers → RAM → Nat → Registers → RAM → Prop where
  | segment {fuel pc w m dest t a} (pos : 0 < fuel)
      (path : Link.Reaches domain (run fuel pc w) m ⟨address dest, t, a⟩) :
      Path domain pc w m dest t a
  | trans {pc w m mid u b dest t a} (first : Path domain pc w m mid u b)
      (last : Path domain mid u b dest t a) : Path domain pc w m dest t a

theorem Path.ret {pc dest : Nat} {w : Registers} {m : RAM} {domain : Nat → Prop}
    (ins : libraryInsn pc = some retInsn) (link : w 1 = address dest) (fits : w 1 < 2^64) :
    Path domain pc w m dest w m := by
  apply Path.segment (fuel := 1) (by decide)
  rw [run, ins]
  change Link.Reaches domain (dispatch 0 (jalrTarget (w 1) 0) w (run 0)) m _
  have aligned : w 1 % 4 = 0 := by rw [link]; unfold address origin; omega
  rw [target_aligned fits aligned, dispatch, if_neg (by omega), if_neg
    (show ¬ (origin ≤ w 1 ∧ w 1 < address 0) by unfold address; omega), link]
  exact ⟨trivial, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
