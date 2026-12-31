import ExecPolicyWriteWordBytes

/-! A predicate uses the same little-endian word as every numeric
result, with the low byte restricted to zero or one. -/
namespace RegScript.RV64.SailProof.PolicyOp.PutBool

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v : Registers} {m : RAM} {k : Nat} {bit : Bool}

def base (v : Registers) := v 2-16
def spill (v : Registers) (m : RAM) := WriteWord.spill v m

def saved (v : Registers) (m : RAM) (bit : Bool) :=
  WriteWord.saved v m bit.toNat

theorem saved.keep (room : 16 ≤ v 2) (away : k < base v ∨ v 2 ≤ k) :
    saved v m bit k = m k := WriteWord.saved.keep room away

theorem saved.link (fits : v 1 < 2^64) :
    readLE (saved v m bit) 8 (base v+8) = v 1 := WriteWord.saved.link fits

theorem saved.value (room : 16 ≤ v 2) (top : v 2 < 2^64)
    (mapped : Mapped domain 16 (base v)) :
    SourceOp.Borrow domain (saved v m bit) (base v) (ReleaseWords.predicate bit) := by
  cases bit <;> exact WriteWord.saved.value room top mapped

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.PutBool
