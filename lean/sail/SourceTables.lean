import Link.Rodata
import RegScript.OperandPrograms

/-! Read the 16 literal bytes, the shared zero span, and the
  little-endian length table from the linked constant section. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}

structure Data (bytes : List Nat) : Prop where
  size : 884 ≤ bytes.length
  literal : ∀ i : Fin 16, readLE (Link.dataBytes bytes) 1 (580 + i.val) = i.val
  zeros : ∀ i : Fin 256, readLE (Link.dataBytes bytes) 1 (596 + i.val) = 0
  lengths : ∀ i : Fin 16, readLE (Link.dataBytes bytes) 2 (852+2 * i.val) =
    RestrictedC.zeroLength i.val

structure Tables (domain : Nat → Prop) (m : RAM) : Prop where
  literal : ∀ i : Fin 16, Mapped domain 1 (0x1b2bc + i.val) ∧ readLE m 1 (0x1b2bc + i.val) = i.val
  zeros : ∀ i : Fin 256, Mapped domain 1 (0x1b2cc + i.val) ∧ readLE m 1 (0x1b2cc + i.val) = 0
  lengths : ∀ i : Fin 16, Mapped domain 2 (0x1b3cc+2 * i.val) ∧
    readLE m 2 (0x1b3cc+2 * i.val) = RestrictedC.zeroLength i.val

theorem Data.tables (data : Data bytes) (rom : Link.Rodata domain 0x1b078 bytes m) :
    Tables domain m := by
  have := data.size
  constructor
  · intro i
    have load := rom.load (offset := 580 + i.val) (n := 1) (by omega)
    rw [← Nat.add_assoc, data.literal] at load
    exact load
  · intro i
    have load := rom.load (offset := 596 + i.val) (n := 1) (by omega)
    rw [← Nat.add_assoc, data.zeros] at load
    exact load
  intro i
  have load := rom.load (offset := 852+2 * i.val) (n := 2) (by omega)
  rw [← Nat.add_assoc, data.lengths] at load
  exact load

theorem Tables.length (data : Tables domain m) (sel : UInt8) :
    let index := 0x1b3cc+2*(sel.toNat%16)
    Mapped domain 2 index ∧ readLE m 2 index = RestrictedC.zeroLength sel.toNat := by
  have load := data.lengths ⟨sel.toNat%16, by omega⟩
  exact ⟨load.1, load.2.trans (by simp [RestrictedC.zeroLength])⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
