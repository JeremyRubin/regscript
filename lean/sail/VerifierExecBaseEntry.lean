import VerifierExecBase
import VerifierBaseEntry
import WalkExecBaseEntry

/-! Use the same linked bytes for the call and the callee switch. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

theorem exec_base_dispatch : BaseDispatch text rodata dataAddress walkStart 3851 :=
  ⟨exec_base, base_op_entry, base_op_table⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
