import ExecSighashFlagCode
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Bind the SIGHASH debit, register source and checked cache slot. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem sighash_flag_code : BaseOp.Sighash.FlagCode code 4483 3595 := by
  constructor
  all_goals first | rw [Indexed.direct_eq]; rfl | intros; rw [Indexed.replay_eq]; rfl | decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
