import VerifierExecBaseEntry
import VerifierBaseByte
import WalkExecBaseByte

/-! Use the release rs_byte leaf for all three first-byte handlers. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

theorem exec_base_reads : BaseReads text rodata dataAddress walkStart 5192 3216 :=
  ⟨exec_base_dispatch, base_op_byte, byte_leaf⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
