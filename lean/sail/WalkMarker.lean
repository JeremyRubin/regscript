import WalkDebit
import RegScript.CHeader

/-! Early success for packed header families and the escape marker. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev early (b : UInt8) := Wire.CHeader.action b 0 false = 1

def hi (b : UInt8) := rv.right b.toNat 4
def lo (b : UInt8) := rv.mask b.toNat 15

theorem early_frame (b : UInt8) (tail : List UInt8) (marked : early b) :
    Wire.frame b tail = some .success := by
  have eq : ∀ i : Fin 256, Wire.CHeader.action (UInt8.ofFin i) 0 false = 1 →
      i.val / 16 = 2 ∨ i.val / 16 = 8 ∨ i.val / 16 = 15 ∨
      (i.val / 16 = 5 ∧ UInt8.ofFin i ≠ 0x50) ∨ UInt8.ofFin i = 0xcf := by decide +kernel
  have cases : b.toNat / 16 = 2 ∨ b.toNat / 16 = 8 ∨ b.toNat / 16 = 15 ∨
      (b.toNat / 16 = 5 ∧ b ≠ 0x50) ∨ b = 0xcf := eq b.toFin marked
  rcases cases with h | h | h | ⟨h,ne⟩ | rfl
  · simp [Wire.frame, h]
  · simp [Wire.frame, h]
  · simp [Wire.frame, h]
  · simp [Wire.frame, h, ne]
  rfl


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
