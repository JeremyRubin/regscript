import VerifierFetch
import ZstdBlockCode

/-! Check the inlined literal decoder and zero-sequence transfer against
  the same linked image used for fetch and register execution. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem zstd_block_entry : Block.EntryCode code 8814 := by
  constructor <;> intro op w <;> rfl

theorem zstd_block_return : Block.ReturnCode code 8814 := by
  constructor <;> intro op w <;> rfl

theorem zstd_block_plain : Block.PlainCode code 8814 := by
  constructor <;> intro op w <;> rfl

theorem zstd_block_sequence : Block.SequenceCode code 8814 10300 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, by decide +kernel, fun _ _ => rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
