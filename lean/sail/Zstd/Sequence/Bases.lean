import Link.Rodata
import RegScript.Zstd.Sequence.Codes
import Verifier

/-! The literal and match length bases are little-endian words in the
release image. Their bounds also justify the sign-extending LW loads. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private theorem within : 0x1094 ≤ rodata.length := by decide +kernel

private abbrev BaseWords (offset count : Nat) (bases : List Nat) :=
  ∀ i : Fin count, let word := readLE (Link.dataBytes rodata) 4 (offset + 4 * i.val)
                   bases[i.val]? = some word ∧ word < 2^17

private theorem llWords : BaseWords 0x1004 36 Zstd.Wire.llBase := by
  unfold BaseWords
  simp only [← Link.read_drop rodata 0x1004]
  decide +kernel
private theorem mlWords : BaseWords 0xef8 53 Zstd.Wire.mlBase := by
  unfold BaseWords
  simp only [← Link.read_drop rodata 0xef8]
  decide +kernel

variable {domain : Nat → Prop} {m : RAM} {i : Nat}

private theorem base_read {offset count p : Nat} {bases : List Nat}
    (rom : Link.Rodata domain dataAddress rodata m) (words : BaseWords offset count bases)
    (addr : dataAddress + offset = p) (fits : offset + 4*count ≤ 0x1094) (small : i < count) :
    Mapped domain 4 (p + 4 * i) ∧ bases[i]? = some (readLE m 4 (p + 4 * i)) ∧
    readLE m 4 (p + 4 * i) < 2^17 := by
  have := within
  obtain ⟨mapped,word⟩ := rom.load (show offset + 4 * i + 4 ≤ rodata.length by omega)
  rw [← Nat.add_assoc,addr] at mapped word
  rw [word]
  exact ⟨mapped,words ⟨i,small⟩⟩

theorem llBase_read (rom : Link.Rodata domain dataAddress rodata m) (lit : i < 36) :
    Mapped domain 4 (0x1c65c + 4 * i) ∧
    Zstd.Wire.llBase[i]? = some (readLE m 4 (0x1c65c + 4 * i)) ∧
    readLE m 4 (0x1c65c + 4 * i) < 2^17 :=
  base_read rom llWords rfl (by decide) lit

theorem mlBase_read (rom : Link.Rodata domain dataAddress rodata m) (mat : i < 53) :
    Mapped domain 4 (0x1c550 + 4 * i) ∧
    Zstd.Wire.mlBase[i]? = some (readLE m 4 (0x1c550 + 4 * i)) ∧
    readLE m 4 (0x1c550 + 4 * i) < 2^17 :=
  base_read rom mlWords rfl (by decide) mat

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
