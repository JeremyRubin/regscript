import RegScript.CSource.Header.Packed
import RegScript.CSource.Header.CallPlan
import RegScript.CSource.Batch.Decode

namespace RegScript.CSource.HeaderBatch

set_option maxRecDepth 8192

def decode := decodeWith RestrictedC.Verifier.Batch.batchRules.visit.body

theorem decoded : (decode PackedArms.arms.call).isSome = true := by rfl
def plan := (decode PackedArms.arms.call).get decoded

theorem recovered : decodeWith BatchDecode.program.visit.body PackedArms.arms.call = some plan := by
  rw [BatchDecode.program_eq]
  exact (Option.some_get decoded).symm

def Plan.allows (p : Plan) (h : UInt8) : Bool :=
  p.first ≤ h.toNat && h.toNat ≤ p.last && h.toNat == p.batch

theorem allows_eq (h : UInt8) : plan.allows h = true ↔ h = 0x5d := by
  have f : ∀ j : Fin 256, plan.allows j.val.toUInt8 = true ↔ j.val.toUInt8 = 0x5d := by decide +kernel
  simpa using f ⟨h.toNat,h.toNat_lt⟩

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

end RegScript.CSource.HeaderBatch
