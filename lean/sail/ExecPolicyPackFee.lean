import Execution.Audit
import RegScript.ReleaseWords

/-! PACK and UNPACK charge one unit through eight bytes and two
  for the only larger supported representation, a ninth byte. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

def packFee (n : Nat) := 1 + (if 8 < n then 1 else 0)

theorem packFee.units {n : Nat} (bound : n ≤ 9) : VM.units (max 8 n) = packFee n := by
  unfold VM.units packFee
  split <;> omega

theorem packFee.compact (x : UInt64) :
    0 < (ReleaseWords.compact x).length ∧ (ReleaseWords.compact x).length ≤ 9 ∧
      VM.units (ReleaseWords.compact x).length = packFee (ReleaseWords.compact x).length := by
  simp only [ReleaseWords.compact, apply_ite List.length, List.length_cons,
    List.length_nil, List.length_reverse, ReleaseWords.word, VM.bigEndian_length]
  split
  · decide
  split
  · decide
  split <;> decide

run_cmd auditExecution

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
