import VerifierExecShaConstants
import ExecTapData

/-! Confirm the tagged midstate embedded in the linked image. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

open Verifier Extensions.StreamingSha

private def encoded : Bytes :=
  [0x23,0xa8,0x65,0xa9,0xb8,0xa4,0x0d,0xa7,
   0x97,0x7c,0x1e,0x04,0xc4,0x9e,0x24,0x6f,
   0xb5,0xbe,0x13,0x76,0x9d,0x24,0xc9,0xb7,
   0xb5,0x83,0xb5,0xd4,0xa8,0xd2,0x26,0xd2,
   0x40,0,0,0,0,0,0,0]

private theorem encoding : encode (taggedState "TapBranch") = encoded := by
  decide +kernel

private theorem tap_bytes : ∀ i : Fin 40,
    some (readLE (Link.dataBytes rodata) 1 (0xcf2 + i.val)) =
      encoded[i.val]?.map UInt8.toNat := by
  have data : ∀ i : Fin 40, some (readLE (Link.dataBytes (rodata.drop 0xcf2)) 1 i.val) =
      encoded[i.val]?.map UInt8.toNat := by decide +kernel
  intro i
  rw [← Link.read_drop]
  exact data i

theorem constants {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : Constants domain m := by
  have size : 0xd1a ≤ rodata.length := by decide +kernel
  have base : dataAddress = 0x1bca0 := rfl
  refine ⟨sha_constants rom, ?_⟩
  rw [tag,encoding]
  have len : encoded.length = 40 := rfl
  refine ⟨by omega,fun i lo hi => rom.mapped i (by omega) (by omega),?_⟩
  intro i b found
  have bound : i < 40 := (List.getElem?_eq_some_iff.mp found).choose
  have val := (rom.load (offset := 0xcf2 + i) (n := 1) (by omega)).2
  rw [show dataAddress + (0xcf2 + i) = 0x1c992 + i by omega] at val
  have loaded := tap_bytes ⟨i,bound⟩
  simp only [found, Option.map_some, Option.some.injEq] at loaded
  exact val.trans loaded

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
