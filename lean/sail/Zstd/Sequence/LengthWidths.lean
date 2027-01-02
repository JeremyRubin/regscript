import VerifierFetch
import Zstd.Sequence.LengthWidthsVerifier
import RegScript.Zstd.Sequence.Codes
import Link.Rodata

/-! Match the two length-width arrays in the release image against
    the wire codes in symbol order. Every accepted request consumes
    at most 49 bits for the offset and the two lengths together. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private structure WidthArray (offset count : Nat) (widths : List Nat) : Prop where
  size : widths.length = count
  bounds : offset+count ≤ rodata.length
  data : (rodata.drop offset).take count = widths
  small : ∀ b ∈ widths, b ≤ 16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem llWidths : WidthArray 0x10ac 36 Zstd.Wire.llBits := by
  constructor <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem mlWidths : WidthArray 0xfe4 53 Zstd.Wire.mlBits := by
  constructor <;> decide +kernel

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM} {fuel : Nat}

private theorem WidthArray.read {offset count p i : Nat} {widths : List Nat}
    (arr : WidthArray offset count widths) (rom : Link.Rodata domain dataAddress rodata m)
    (addr : dataAddress+offset = p) (small : i < count) :
    Mapped domain 1 (p + i) ∧ widths[i]? = some (readLE m 1 (p + i)) ∧ readLE m 1 (p + i) ≤ 16 := by
  have inside : i < widths.length := by rw [arr.size]; exact small
  let val := widths[i]
  have found : widths[i]? = some val := List.getElem?_eq_getElem inside
  have bound := arr.small val (List.mem_of_getElem? found)
  have raw := congrArg (fun xs => xs[i]?) arr.data
  rw [List.getElem?_take_of_lt small,List.getElem?_drop,found] at raw
  have := arr.bounds
  obtain ⟨mapped,byte⟩ := rom.load (show offset + i+1 ≤ rodata.length by omega)
  rw [← Nat.add_assoc,addr] at mapped byte
  have eq : readLE m 1 (p + i) = val := by
    rw [byte,readLE,Link.dataBytes,raw]
    simpa [readLE] using UInt8.toNat_ofNat_of_lt' (show val < 256 by omega)
  rw [eq]
  exact ⟨mapped,found,bound⟩

theorem zstdLengthWidths (hit : Link.AtPC text domain s fuel (ZstdPC.block+1021) w m)
    (lit : w 13 < 36) (matchLen : w 16 < 53) (offset : w 10 ≤ 17)
    (rom : Link.Rodata domain dataAddress rodata m) :
    ∃ r, r 5 = 0x1cd4c+w 13 ∧ Zstd.Wire.llBits[w 13]? = some (r 6) ∧
      r 7 = r 17+w 10+r 6 ∧ Zstd.Wire.mlBits[w 16]? = some (r 17) ∧
      r 6 ≤ 16 ∧ r 17 ≤ 16 ∧ r 7 ≤ 49 ∧
      (∀ i, i ∉ [5,6,7,17] → r i = w i) ∧
      Link.AtPC text domain s (fuel+11) (if w 31 < r 7 then ZstdPC.block+502 else ZstdPC.block+1032) r m := by
  obtain ⟨ll,litEq,litWidth⟩ := llWidths.read (p := 0x1cd4c) rom rfl lit
  obtain ⟨ml,matchEq,matchWidth⟩ := mlWidths.read (p := 0x1cc84) rom rfl matchLen
  obtain ⟨r,ptr,a,sum,b,kept,done⟩ := zstd_sequence_length_widths.run verifier_image hit
    lit matchLen offset ll rfl ml rfl
  exact ⟨r,ptr,by rwa [a],by rwa [a,b],by rwa [b],by omega,by omega,by omega,kept,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
