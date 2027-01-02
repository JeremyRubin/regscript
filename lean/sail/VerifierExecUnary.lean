import WalkExecUnaryCode
import VerifierExecSchnorr
import VerifierExtended

/-! Check the row dispatch, conversion table and local-call target
against the linked program image. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Unary

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem exec_unary_code : ExecCode code walkStart 5693 := by
  constructor <;> rw [Indexed.replay_eq] <;> intros <;> rfl

private theorem kinds : ∀ t : Fin 256, 80 ≤ t.val →
    readLE (Link.dataBytes rodata) 1 (300 + (t.val / 16-5)) = (kind (UInt8.ofFin t)).toNat := by
  decide +kernel

theorem exec_unary : Linked text rodata dataAddress walkStart 2548 5693 := by
  refine ⟨unary_scan_code, byte_leaf, exec_unary_code, exec_short_schnorr, ?_⟩
  intro domain m rom tag high
  have size : 311 ≤ rodata.length := by decide +kernel
  have := tag.toNat_lt
  have load := rom.load (offset := 300 + (tag.toNat/16-5)) (n := 1) (by omega)
  rw [← Nat.add_assoc] at load
  exact ⟨load.1, load.2.trans (kinds tag.toFin high)⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
