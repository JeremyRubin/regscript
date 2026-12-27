import Link.Leaf
import RegScript.RV.Verifier.OperandReader

/-! Operand spans and signed tag loads are shared by preflight and
  the execution handlers. -/
namespace RegScript.RV64.SailProof.WalkBatch

noncomputable section

structure Borrowed (domain : Nat → Prop) (dst ptr k : Nat) (a : RAM) (bs : List UInt8) : Prop where
  slot : Mapped domain 8 dst
  pointer : readLE a 8 dst = ptr
  fits : ptr+k ≤ 2^64
  mapped : Mapped domain k ptr
  bytes : ∀ i, i < k → ∀ b, bs[i]? = some b → readLE a 1 (ptr + i) = b.toNat

namespace Equality

theorem tag_bits (tag : UInt8) :
    (rv.signedKey (rv.signed 8 tag.toNat) < rv.signedKey 0 ↔ ¬ tag.toNat < 128) ∧
    rv.mask (rv.signed 8 tag.toNat) 255 = tag.toNat ∧
    (¬ tag.toNat < 128 → rv.mask tag.toNat 127 = tag.toNat-128) :=
  (show ∀ i : Fin 256,
    (rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔ ¬ i.val < 128) ∧
    rv.mask (rv.signed 8 i.val) 255 = i.val ∧
    (¬ i.val < 128 → rv.mask i.val 127 = i.val-128) by decide +kernel) tag.toFin

end Equality

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
