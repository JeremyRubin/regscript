import Zstd.Huffman.StreamsState

/-! A stream of n bytes ends in a nonzero marker. Bytes before
    the marker contribute eight bits each. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

def budget (input : ByteArray) (off n : Nat) : Nat :=
  8*(n-1)+(Zstd.byteAt input (off+(n-1))).log2

def markerBits (input : ByteArray) (off n : Nat) : Option Nat :=
  if n = 0 ∨ Zstd.byteAt input (off+(n-1)) = 0 then none else some (budget input off n)

theorem startBits (input : ByteArray) :
    Zstd.startBits input = markerBits input 0 input.size := by
  by_cases empty : input.size = 0
  · rw [Zstd.startBits,getElem?_neg _ _ (by omega),markerBits,if_pos (.inl empty)]
    rfl
  have inside : input.size-1 < input.size := by omega
  rw [Zstd.startBits,getElem?_pos input _ inside,markerBits,budget,Nat.zero_add,
    Zstd.byteAt,getElem?_pos input _ inside]
  by_cases zero : input[input.size-1] = 0
  · simp [zero,guard]
  have nonzero : input[input.size-1].toNat ≠ 0 := fun eq => zero (UInt8.toNat_inj.mp eq)
  simp [guard,zero,empty,nonzero]

theorem sliceBits {off n : Nat} (fits : off+n ≤ input.size) :
    Zstd.startBits (input.extract off (off+n)) = markerBits input off n := by
  rw [startBits,markerBits,markerBits,budget,budget,ByteArray.size_extract,Nat.zero_add]
  rw [show min (off+n) input.size-off = n by omega]
  by_cases empty : n = 0
  · rw [if_pos (.inl empty),if_pos (.inl empty)]
  have inside : n-1 < (input.extract off (off+n)).size := by rw [ByteArray.size_extract]; omega
  rw [Zstd.byteAt,Zstd.byteAt,getElem?_pos (input.extract off (off+n)) _ inside,ByteArray.getElem_extract,
    getElem?_pos input _ (by omega)]

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (v : Registers) (m : RAM) (out : Option RAM) : Prop :=
  match out with
  | none => Reject text domain s start v m
  | some a => Stable v m a ∧ ∃ k t, Keep v t ∧ Link.AtPC text domain s k (start+130) t a


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
