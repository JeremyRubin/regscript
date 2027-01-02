import ExecShaABI
import Link.Rodata
import RegScript.RV.Verifier.Image

/-! Prove the compression constants and the final padding source from
  the bytes linked into the verifier image. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

open Verifier

-- Drop the unrelated ROM prefix once before checking each table.
private theorem sha_words : ∀ i : Fin 64,
    readLE (Link.dataBytes rodata) 4 (0xdd0 + 4 * i.val) = Sha256Core.constants[i.val]!.toNat := by
  have words : ∀ i : Fin 64, readLE (Link.dataBytes (rodata.drop 0xdd0)) 4 (4 * i.val) =
      Sha256Core.constants[i.val]!.toNat := by decide +kernel
  intro i
  rw [← Link.read_drop]
  exact words i

private theorem sha_pad : ∀ i : Fin 64,
    some (readLE (Link.dataBytes rodata) 1 (0xed0 + i.val)) =
      ((0x80 :: List.replicate 63 0 : Bytes)[i.val]?).map UInt8.toNat := by
  have pad : ∀ i : Fin 64, some (readLE (Link.dataBytes (rodata.drop 0xed0)) 1 i.val) =
      ((0x80 :: List.replicate 63 0 : Bytes)[i.val]?).map UInt8.toNat := by decide +kernel
  intro i
  rw [← Link.read_drop]
  exact pad i

theorem sha_constants {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : ExtensionOp.Sha.Constants domain m := by
  have size : 0xf10 ≤ rodata.length := by decide +kernel
  have base : dataAddress = 0x1bca0 := rfl
  refine ⟨fun i lo hi => rom.mapped i (by omega) (by omega), ?_, ?_⟩
  · intro i bound
    have val := (rom.load (offset := 0xdd0+4 * i) (n := 4) (by omega)).2
    rw [show dataAddress + (0xdd0+4 * i) = 0x1ca70+4 * i by omega] at val
    exact val.trans (sha_words ⟨i,bound⟩)
  refine ⟨by decide, fun i lo hi => rom.mapped i (by omega) (by
    simp only [List.length_cons, List.length_replicate] at hi; omega), ?_⟩
  intro i b found
  have bound : i < 64 := (List.getElem?_eq_some_iff.mp found).choose
  have val := (rom.load (offset := 0xed0 + i) (n := 1) (by omega)).2
  rw [show dataAddress + (0xed0 + i) = 0x1cb70 + i by omega] at val
  have padded := sha_pad ⟨i,bound⟩
  simp only [found, Option.map_some, Option.some.injEq] at padded
  exact val.trans padded

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
