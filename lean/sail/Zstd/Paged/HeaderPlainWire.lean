import Zstd.Paged.HeaderPlainCode
import Zstd.Paged.HeaderBytes
import Zstd.Paged.Pending

/-! Raw and repeated literal sections have exact byte costs. A repeated
    section always consumes its single value even for a count of zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



def plainData (u : Registers) (m : RAM) : ByteArray :=
  if kind (byte u m) = 0 then bytes m (u 11+width u m) (literalCount u m)
  else ⟨Array.replicate (literalCount u m) (m (u 11+width u m))⟩

theorem plainData.size (u : Registers) (m : RAM) :
    (plainData u m).size = literalCount u m := by
  unfold plainData
  split
  · exact bytes.size _ _ _
  simp [ByteArray.size]

theorem plainData.get {i : Nat} (h : i < (plainData u m).size) :
    (plainData u m)[i] = m (u 11+width u m + Literal.sourceStep (kind (byte u m)) i) := by
  by_cases raw : kind (byte u m) = 0
  · simp [Literal.sourceStep,plainData,raw,readByte]
  simp [Literal.sourceStep,plainData,raw,ByteArray.getElem_eq_getElem_data]

def plainTail (u : Registers) (m : RAM) :=
  bytes m (u 11+used u m) (u 12-used u m)

def wire (u : Registers) (m : RAM) (prior : Option Zstd.Huffman) :=
  Zstd.wireReadLiterals Zstd.bitRead (bytes m (u 11) (u 12)) (u 14) prior

theorem plainWire (prior : Option Zstd.Huffman) (raw : kind (byte u m) ≤ 1) :
    wire u m prior =
      if plainInvalid u m then none else some (plainData u m,prior,plainTail u m) := by
  have range := plainWidth.bounds (byte u m)
  change 1 ≤ width u m ∧ width u m ≤ 3 at range
  rw [wire,Zstd.wireReadLiterals,Zstd.readLiteralsWith,le]
  by_cases empty : u 12 < 1
  · rw [if_neg (by omega),if_pos (show plainInvalid u m by unfold plainInvalid; omega)]
    rfl
  rw [if_pos (by omega)]
  simp only [bind,Option.bind,← byte.eq_def,
    show byte u m % 4 = kind (byte u m) from rfl,if_pos raw,plainWidthEq,le]
  by_cases short : u 12 < width u m
  · rw [if_neg (by omega),if_pos (show plainInvalid u m by unfold plainInvalid; omega)]
  rw [if_pos (by omega)]
  simp only [plainCount,guard]
  by_cases excess : u 14 < literalCount u m
  · rw [if_neg (by omega),if_pos (show plainInvalid u m by unfold plainInvalid; omega)]
    rfl
  rw [if_pos (by omega)]
  simp only [pure,plainData,plainTail,bytes.size,extract (Nat.le_refl _)]
  by_cases single : kind (byte u m) = 0
  · simp only [if_pos single,slice]
    by_cases fits : width u m+literalCount u m ≤ u 12
    · rw [if_pos fits,if_neg (by unfold plainInvalid used cost; rw [if_pos single]; omega)]
      simp [used,cost,single]
    rw [if_neg fits,if_pos (by unfold plainInvalid used cost; rw [if_pos single]; omega)]
  simp only [if_neg single]
  by_cases room : width u m < u 12
  · rw [getElem?_pos _ _ (by rw [bytes.size]; exact room),readByte,
      if_neg (by unfold plainInvalid used cost; rw [if_neg single]; omega)]
    simp [used,cost,single]
  rw [getElem?_neg _ _ (by rw [bytes.size]; omega),
    if_pos (by unfold plainInvalid used cost; rw [if_neg single]; omega)]
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
