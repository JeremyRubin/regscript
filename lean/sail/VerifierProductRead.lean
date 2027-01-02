import RegScript.RV.Verifier.Indexed
import VerifierPolicyVerify
import ExecProductReadCode

/-! Check the byte and source calls at all four packed product sites. -/
namespace RegScript.RV64.SailProof

open Verifier ProductOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem product_left : ReadCode code 4982 (4982+38) 2345 3392 := by
  constructor <;> intros <;>
    first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

private theorem product_right : ReadCode code 4982 (4982+92) 2345 3392 := by
  constructor <;> intros <;>
    first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

private theorem product_first_addend : ReadCode code 4982 (4982+168) 2345 3392 := by
  constructor <;> intros <;>
    first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

private theorem product_second_addend : ReadCode code 4982 (4982+222) 2345 3392 := by
  constructor <;> intros <;>
    first | (rw [Indexed.replay_eq] <;> rfl) | (rw [Indexed.direct_eq] <;> rfl) | decide +kernel

theorem product_read (arg : ProductOp.Operand) :
    ReadCode code 4982 (4982+arg.start) 2345 3392 := by
  cases arg
  · exact product_left
  · exact product_right
  · exact product_first_addend
  exact product_second_addend

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
