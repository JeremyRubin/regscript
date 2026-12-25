import VerifierExecBankFrame
import ExecBankDispatch

/-! The eight resolved jump-table entries are read from the installed image. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem bank_dispatch : BankOp.Dispatch code rodata dataAddress 3453 := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro domain m rom i
  have table : ∀ j : Fin 8, 548 + 4*j.val + 4 ≤ rodata.length ∧
      readLE (Link.dataBytes rodata) 4 (548 + 4*j.val) = address (3453+BankOp.arm j.val) ∧
      address (3453+BankOp.arm j.val) < 2^31 := by decide +kernel
  exact BankOp.Target.ofData rom (table i).1 (table i).2.1 (table i).2.2

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
