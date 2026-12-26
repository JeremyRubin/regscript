import Zstd.Paged.HeaderState

/-! All Huffman size fields, input slices and the reuse bit are taken
    from the same RAM as the linked compressed-block entry. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



def choose (kind : Nat) (prior : Option Zstd.Huffman) (input : ByteArray) :=
  if kind = 2 then Zstd.readHuffman Zstd.wireBuildFse Zstd.bitRead input
  else prior.map (·,input)

def decode (count format : Nat) (tail : ByteArray) (parsed : Option (Zstd.Huffman × ByteArray)) :
    Option (ByteArray × Option Zstd.Huffman × ByteArray) := do
  let (tree,stream) ← parsed
  let lit ← Zstd.decodeHuffman Zstd.prepareTable (Zstd.decodeStream Zstd.grouped)
    tree stream count (format != 0)
  return (lit,some tree,tail)

theorem codedWire (prior : Option Zstd.Huffman) (tag : 1 < kind (byte u m)) :
    wire u m prior = if Coded.invalid u m then none else
      decode (decodedSize u m) (format (byte u m))
        (bytes m (codedData u m+encodedSize u m) (codedLeft u m-encodedSize u m))
        (choose (kind (byte u m)) prior (bytes m (codedData u m) (encodedSize u m))) := by
  have range := codedWidth.bounds (byte u m)
  have left : codedLeft u m = u 12-codedWidth (byte u m) := rfl
  rw [wire,← Zstd.readLiterals_eq,Zstd.readLiterals,Zstd.buildFse_eq,Zstd.readLiteralsWith,le]
  by_cases empty : u 12 < 1
  · rw [if_neg (by omega),if_pos (show Coded.invalid u m from .inl (by omega))]
    rfl
  rw [if_pos (by omega)]
  simp only [bind,Option.bind_some,← byte.eq_def,
    show byte u m % 4 = kind (byte u m) from rfl,if_neg (show ¬kind (byte u m) ≤ 1 by omega)]
  change ((Zstd.le (bytes m (u 11) (u 12)) 0 (codedWidth (byte u m))).bind _) = _
  rw [le]
  by_cases short : u 12 < codedWidth (byte u m)
  · rw [if_neg (by omega),if_pos (show Coded.invalid u m from .inl short)]
    rfl
  rw [if_pos (by omega),Option.bind_some]
  change ((guard (0 < decodedSize u m ∧ decodedSize u m ≤ u 14) : Option Unit).bind _) = _
  rw [guard]
  by_cases bad : decodedSize u m = 0 ∨ u 14 < decodedSize u m
  · rw [if_neg (by omega),if_pos (show Coded.invalid u m by unfold Coded.invalid; omega)]
    rfl
  rw [if_pos (by omega)]
  change ((Zstd.slice (bytes m (u 11) (u 12)) (codedWidth (byte u m)) (encodedSize u m)).bind _) = _
  rw [slice]
  by_cases invalid : Coded.invalid u m
  · rw [if_pos invalid,if_neg (by unfold Coded.invalid at invalid; omega)]
    rfl
  rw [if_neg invalid,if_pos (by unfold Coded.invalid at invalid; omega),Option.bind_some,
    bytes.size,extract (Nat.le_refl _)]
  by_cases new : kind (byte u m) = 2 <;>
    simp only [new,↓reduceIte,decode,choose,bind,codedLeft,codedData,Nat.sub_sub,Nat.add_assoc] <;> rfl

theorem atHeader (prior : Option Zstd.Huffman) (h : Coded.Header u m t) :
    wire u m prior = decode (t 8) (t 19) (bytes m (t 9) (t 18))
      (choose (kind (byte u m)) prior (bytes m (t 12) (t 23))) := by
  have := h.available
  have := h.positive
  have := h.fits
  have := h.enough
  rw [codedWire prior h.coded,if_neg (by unfold Coded.invalid; omega),h.count,h.form,
    h.next,h.len,h.data,h.size]
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
