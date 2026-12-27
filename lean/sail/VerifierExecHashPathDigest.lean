import ExecHashPathDigestCode
import VerifierLeaf

/-! Both PATH digest call sites and their memcpy targets. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem hash_path_digest : HashOp.PathDigestCode code 5908 := by
  refine ⟨⟨fun _ _ => rfl, ?_, fun _ => rfl, fun _ _ => rfl, by decide +kernel⟩,
    ⟨fun _ _ => rfl, ?_, fun _ => rfl, fun _ _ => rfl, by decide +kernel⟩⟩
  all_goals as_aux_lemma => exact fun _ _ => rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
