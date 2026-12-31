import Zstd.Paged.Compressed
import Zstd.Huffman.Header
import Zstd.Huffman.Sizes
import Zstd.Huffman.Weight
import Zstd.Huffman.StreamReturn
import Zstd.Huffman.SequenceState
import Zstd.Huffman.EmitState

/-! The previous tree may be missing or already installed. A fresh
    block can overwrite its log and lookup rows. Both paths retain
    the sequence tables and the caller's other memory. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}


def Previous (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat) :
    Option Zstd.Huffman → Prop
  | none => readLE m 4 (u 10+8) = 0
  | some tree => Emit.CodeTable domain m (u 10) work (Zstd.prepareTable tree.runs) tree.log

def Outside (u : Registers) (work : Nat) (m z : RAM) :=
  ∀ i, (i < sp u-320 ∨ u 2 ≤ i) → (i < u 10+8 ∨ u 10+12 ≤ i) →
    (i < work+5120 ∨ work+9216 ≤ i) → z i = m i

def Rejected (domain : Nat → Prop) (u : Registers) (m : RAM) (work pc : Nat) (s : Cpu) :=
  ∃ k v z, Preserved u v ∧ v 10 = 0 ∧ Outside u work m z ∧ Link.AtPC text domain s k pc v z

theorem scratchOutside (ctx : Compressed domain u m work) (scratch : Scratch u m a) :
    Outside u work m a :=
  fun i free _ _ => scratch.outside ctx.input.space i (by omega)

theorem reject (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (fixed : Fixed u t) (scratch : Scratch u m a)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+502) t a) : Rejected domain u m work pc s := by
  obtain ⟨v,same,value,path⟩ := zstd_block_return.rejectAt verifier_image ctx.input.toStack
    link hit fixed scratch
  exact ⟨_,v,a,same,value,scratchOutside ctx scratch,path⟩

theorem state (ctx : Compressed domain u m work) (scratch : Scratch u m a) :
    readLE a 8 (u 10) = work ∧ readLE a 4 (u 10+8) = readLE m 4 (u 10+8) := by
  have := ctx.frame
  exact ⟨(read_same _ _ fun i l _ => scratch.outside ctx.input.space i (.inr (by omega))).trans
    ctx.base,read_same _ _ fun i l _ => scratch.outside ctx.input.space i (.inr (by omega))⟩

structure Header (u : Registers) (m : RAM) (t : Registers) : Prop extends CodedSizes u t m where
  enough : codedWidth (byte u m) ≤ u 12
  coded : 1 < kind (byte u m)

theorem Header.bounds (h : Header u m t) : u 11 ≤ t 12 ∧
    t 12+t 23 = t 9 ∧ t 9+t 18 = u 11+u 12 := by
  have := h.enough
  have available := h.available
  rw [h.data,h.size,h.next,h.len]
  unfold codedData codedLeft at *
  omega

theorem Header.fields (h : Header u m t) (ctx : Compressed domain u m work) :
    readLE (codedRAM u m) 4 (sp u+104) = kind (byte u m) ∧
    readLE (codedRAM u m) 4 (sp u+108) = t 8 ∧
    readLE (codedRAM u m) 8 (sp u+192) = t 9 ∧
    readLE (codedRAM u m) 8 (sp u+200) = t 18 := by
  rw [h.count,h.next,h.len]
  exact codedRAM.fields ctx.input h.enough h.available

theorem Header.countBound (h : Header u m t) (ctx : Compressed domain u m work) :
    t 8 ≤ 131072 := by rw [h.count]; exact Nat.le_trans h.fits ctx.limit

/-- At the shared setup instruction the compressed description, if
    present, has been consumed. The payload ends at the same cursor. -/
structure Ready (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat)
    (t r : Registers) (z : RAM) (tree : Zstd.Huffman) : Prop extends Fixed u r where
  fields : ∀ i, i ∈ [8,9,10,13,14,18,19] → r i = t i
  beginAt : t 12 ≤ r 12
  endsAt : r 12+r 23 = t 9
  table : Emit.CodeTable domain z (u 10) work (Zstd.prepareTable tree.runs) tree.log
  mem : TreeMemory u work (codedRAM u m) z

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
