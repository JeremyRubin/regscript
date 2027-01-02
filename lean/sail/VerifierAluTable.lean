import Link.Rodata
import RegScript.RV.Verifier.Image
import RegScript.Extensions.Alu

/-! The verifier indexes little-endian halfwords. Bound the recovered
mode by checking every assigned entry against the generated table. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open Verifier

set_option maxRecDepth 65536
set_option maxHeartbeats 14000000

-- A sequential check avoids traversing the rodata prefix for every index.
private def equalWords : List Nat → List Nat → Bool
  | _, [] => true
  | l::h::bs, e::es =>
    (e == readLE (Link.dataBytes (l::h::bs)) 2 0) && e < 2560 && equalWords bs es
  | _, _ => false

private theorem wordAt (bs es : List Nat) (ok : equalWords bs es) (i : Nat) (bound : i < es.length) :
    let e := readLE (Link.dataBytes bs) 2 (2 * i)
    es[i]? = some e ∧ e < 2560 := by
  induction es generalizing bs i with
  | nil => simp at bound
  | cons e es ih =>
    match bs with
    | [] | [_] => contradiction
    | l::h::rest =>
      simp only [equalWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      cases i with
      | zero => exact ⟨congrArg some ok.1.1, ok.1.1 ▸ ok.1.2⟩
      | succ i =>
        have val := ih rest ok.2 i (by simpa using bound)
        have shift := Link.read_drop (l::h::rest) 2 2 (2 * i)
        rw [show 2 + 2 * i = 2 * (i+1) by omega] at shift
        dsimp only
        rw [← shift]
        exact val

private theorem packed : equalWords (rodata.drop 0x484) (aluTable.toList.take 996) := by decide +kernel

private theorem entries (i : Fin 996) :
    let e := readLE (Link.dataBytes rodata) 2 (0x484 + 2 * i.val)
    aluTable[i.val]? = some e ∧ e < 2560 := by
  have size : (aluTable.toList.take 996).length = 996 := by decide +kernel
  have matchAt := wordAt _ _ packed i.val (by rw [size]; exact i.isLt)
  have small := i.isLt
  simpa only [List.getElem?_take, small, ↓reduceIte, Array.getElem?_toList, Link.read_drop] using matchAt

theorem lookup {domain : Nat → Prop} {m : RAM} (rom : Link.Rodata domain dataAddress rodata m)
    {slot : Nat} (bound : slot < 996) :
    Mapped domain 2 (0x1badc + 2 * slot) ∧
      ∃ e, readLE m 2 (0x1badc + 2 * slot) = e ∧ aluTable[slot]? = some e ∧ e < 2560 := by
  have size : 0xc4c ≤ rodata.length := by decide +kernel
  obtain ⟨mapped, word⟩ := rom.load (offset := 0x484 + 2 * slot) (n := 2) (by omega)
  rw [show dataAddress + (0x484 + 2 * slot) = 0x1badc + 2 * slot by unfold dataAddress; omega]
    at mapped word
  exact ⟨mapped, _, word, entries ⟨slot,bound⟩⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
