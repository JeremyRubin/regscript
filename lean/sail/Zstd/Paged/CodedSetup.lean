import Zstd.Paged.CodedStreams

/-! Both tree kinds enter the same one- or four-stream cursor
    setup. Its malformed-marker exits return through the block's
    own epilogue, preserving the surrounding decoder. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}


def cursorRAM (r : Registers) (z : RAM) (input : ByteArray) :=
  if r 19 = 0 then (Zstd.startBits input).map (Streams.cursor r (Streams.setup r z (r 8)) 112 0)
  else Streams.fourRAM r z input

theorem Ready.rejectStreams (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (bad : Streams.Reject text domain s ZstdPC.block r z) : Rejected domain u m work pc s := by
  obtain ⟨k,v,b,keep,stable,exit⟩ := bad
  have fixed := keep.fixed ready.toFixed
  have pop : ∃ k j, Fixed u j ∧ j 11 = 0 ∧ Link.AtPC text domain s k (ZstdPC.block+503) j b := by
    rcases exit with fail | ⟨zero,finish⟩
    · exact ⟨_,_,fixed.keep (Preserved.put_reg _ 11 _ rfl),rfl,
        fail.then_tail verifier_image (by decide) (zstd_block_return.reject rv v)⟩
    exact ⟨k,v,fixed,zero,finish⟩
  obtain ⟨_,j,same,zero,path⟩ := pop
  obtain ⟨v,held,value,endPC⟩ := zstd_block_return.finish verifier_image ctx.input.toStack link path
    same (by rw [zero]; decide) (ready.saved ctx stable)
  exact ⟨_,v,b,held,value.trans zero,ready.outside ctx stable,endPC⟩

def Setup (domain : Nat → Prop) (u : Registers) (m : RAM) (work pc : Nat)
    (t r : Registers) (z : RAM) (tree : Zstd.Huffman) (s : Cpu) :=
  match cursorRAM r z (bytes m (r 12) (r 23)) with
  | none => Rejected domain u m work pc s
  | some a => ∃ k j, Installed domain u m work t r j z a tree ∧
      Link.AtPC text domain s k (ZstdPC.block+130) j a

theorem Ready.setup (ready : Ready domain u m work t r z tree)
    (ctx : Compressed domain u m work) (h : Header u m t) (link : u 1 = address pc)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+213) r z) :
    Setup domain u m work pc t r z tree s := by
  let input := bytes m (r 12) (r 23)
  have check : Streams.Result text domain s ZstdPC.block r z (cursorRAM r z input) := by
    unfold cursorRAM
    split
    · exact Streams.zstdSingle hit (ready.input ctx h) ‹_›
    exact Streams.zstdFour hit (ready.input ctx h) ‹_›
  unfold Setup
  cases result : cursorRAM r z (bytes m (r 12) (r 23)) with
  | none =>
    change cursorRAM r z input = none at result
    rw [result] at check
    exact ready.rejectStreams ctx link check
  | some a =>
    change cursorRAM r z input = some a at result
    rw [result] at check
    obtain ⟨stable,k,j,keep,path⟩ := check
    exact ⟨k,j,ready.install ctx h keep stable,path⟩

theorem priorTree (ctx : Compressed domain u m work) (hit : Link.AtPC text domain s fuel ZstdPC.block u m)
    (link : u 1 = address pc) (tag : kind (byte u m) = 3)
    {prior : Option Zstd.Huffman} (prev : Previous domain u m work prior) :
    if invalid u m then Rejected domain u m work pc s
    else match prior with
    | none => Rejected domain u m work pc s
    | some tree => ∃ t r, Header u m t ∧ r 12 = t 12 ∧ r 23 = t 23 ∧
        Ready domain u m work t r (codedRAM u m) tree ∧
        Setup domain u m work pc t r (codedRAM u m) tree s := by
  have parsed := header ctx hit link (by omega)
  split at parsed
  · rw [if_pos ‹_›]
    exact parsed
  rw [if_neg ‹_›]
  obtain ⟨k,t,h,path⟩ := parsed
  rw [if_neg (by omega)] at path
  have found := reuse ctx link h path prev
  cases prior with
  | none => exact found
  | some tree =>
    obtain ⟨_,r,base,len,ready,first⟩ := found
    exact ⟨_,_,h,base,len,ready,ready.setup ctx h link first⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
