import WalkConstantID
import WalkExtendedTxPrefix

/-! Split family d at the selector thresholds of the linked code.
Field row 4 is handled by the shared TXGET reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {b kind : UInt8} {bs : List UInt8}

private theorem opcode (family : b.toNat / 16 = 13) :
    Extensions.opcode b bs = match bs.head? with
    | some k => if 0x38 ≤ k ∧ k ≤ 0x3e then some .initial
                else if k / 16 = 4 then some .txGet else none
    | none => none := by
  have empty : Extensions.opcode b [] = none :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      x.toNat / 16 = 13 → Extensions.opcode x [] = none by decide +kernel) b.toFin family
  unfold Extensions.opcode at empty ⊢
  split
  · rename_i op eq
    rw [eq] at empty
    contradiction
  simp [family]
  rfl

theorem empty (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 13) :
    ReleaseRange.physical Extensions.reader dir current depth b [] = none := by
  rw [ReleaseRange.physical, Extensions.reader, opcode family]
  simp only [List.head?_nil, Extensions.Packing.scan_unary family]
  rfl

def size (k : UInt8) := if 79 < k.toNat ∧ lo k = 15 then 2 else 1

private theorem facts (k : UInt8) :
      (hi k ≠ 4 → k / 16 ≠ 4) ∧
      (0x38 ≤ k ∧ k ≤ 0x3e → (47 < k.toNat ∧ k.toNat ≤ 63) ∧ ¬(k = 0x37 ∨ k = 0x3f)) ∧
      (k = 0x37 ∨ k = 0x3f → 47 < k.toNat ∧ k.toNat ≤ 63) ∧
      (k ≥ 0x50 ∧ k % 16 = 15 ↔ 79 < k.toNat ∧ lo k = 15) :=
    (show ∀ i : Fin 256, let k := UInt8.ofFin i
      (hi k ≠ 4 → k / 16 ≠ 4) ∧
      (0x38 ≤ k ∧ k ≤ 0x3e → (47 < k.toNat ∧ k.toNat ≤ 63) ∧ ¬(k = 0x37 ∨ k = 0x3f)) ∧
      (k = 0x37 ∨ k = 0x3f → 47 < k.toNat ∧ k.toNat ≤ 63) ∧
      (k ≥ 0x50 ∧ k % 16 = 15 ↔ 79 < k.toNat ∧ lo k = 15) by decide +kernel) k.toFin

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 13) (other : hi kind ≠ 4) :
    ReleaseRange.physical Extensions.reader dir current depth b (kind::bs) =
      if 47 < kind.toNat ∧ kind.toNat ≤ 63 then Constant.specFrame kind bs
      else Wire.fixed (size kind) (kind::bs) := by
  obtain ⟨row, initial, marker, long⟩ := facts kind
  rw [ReleaseRange.physical, Extensions.reader, opcode family]
  simp only [List.head?_cons, row other, ↓reduceIte]
  by_cases tagged : 0x38 ≤ kind ∧ kind ≤ 0x3e
  · rw [if_pos tagged, if_pos (initial tagged).1, Constant.specFrame,
      if_neg (initial tagged).2]
    rfl
  rw [if_neg tagged]
  simp only [Extensions.Packing.scan_unary family, List.headD_cons, long]
  by_cases reserved : kind = 0x37 ∨ kind = 0x3f
  · rw [if_pos reserved, if_pos (marker reserved), Constant.specFrame, if_pos reserved]
    rfl
  rw [if_neg reserved]
  by_cases spec : 47 < kind.toNat ∧ kind.toNat ≤ 63
  · rw [if_pos spec, Constant.specFrame, if_neg reserved, if_neg (by omega)]
    rfl
  rw [if_neg spec, size]
  split
  · cases bs <;> rfl
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
