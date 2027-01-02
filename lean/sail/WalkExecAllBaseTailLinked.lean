import ExecBaseCalls
import VerifierLeaf
import RegScript.RV.Verifier.Indexed

/-! Check the linked rs_base_op tails into rs_hash_op and rs_packed_slice. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

theorem baseTails : BaseTails code 4178 6631 3950 := by
  exact ⟨⟨by rw [Indexed.replay_eq]; intros; rfl, by rw [Link.tailTarget, Indexed.fetch_eq, Indexed.fetch_eq]; rfl⟩, by rw [Indexed.replay_eq]; intros; rfl,
    ⟨by rw [Indexed.replay_eq]; intros; rfl, by rw [Link.tailTarget, Indexed.fetch_eq, Indexed.fetch_eq]; rfl⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
