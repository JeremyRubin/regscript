import Zstd.Paged.HeaderState

/-! A plain literal descriptor points into the incoming block. Both
    Huffman and sequence table state survive this path unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 80000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



private theorem retained (ctx : Compressed domain u m work)
    (prev : Coded.Previous domain u m work prior) :
    Coded.Previous domain u (prepared u m) work prior := by
  have := ctx.frame
  have := ctx.above
  have same := (prepared.scratch u m).outside ctx.input.space
  cases prior with
  | none =>
    simp only [Coded.Previous] at prev ⊢
    exact (read_same _ _ fun i lo _ => same i (.inr (by omega))).trans prev
  | some tree =>
    simp only [Coded.Previous] at prev ⊢
    apply prev.same <;> exact fun i lo _ => same i (.inr (by omega))

private theorem plainStored (ctx : Compressed domain u m work)
    (raw : kind (byte u m) ≤ 1) (room : used u m ≤ u 12) :
    Pending.Plain (Block.sp u) (u 11) (u 11+u 12) (kind (byte u m)) (u 11+width u m)
      (prepared u m) (plainData u m) := by
  unfold used at room
  obtain ⟨ptr,tag,len⟩ := prepared.fields (m := m) ctx.input (by omega)
  have := literalCount.fits u m
  refine ⟨by omega,?_,raw,by rw [plainData.size]; omega,ptr,tag,len.trans (plainData.size _ _).symm,?_⟩
  · rw [plainData.size]
    change u 11+width u m+cost u m ≤ u 11+u 12
    omega
  intro i inside
  rw [plainData.get]
  have := ctx.frame
  have := ctx.data
  exact (prepared.scratch u m).outside ctx.input.space _ (.inr (by omega))

theorem plain (ctx : Compressed domain u m work) (hit : Link.AtPC text domain s fuel ZstdPC.block u m)
    (link : u 1 = address pc) (prev : Coded.Previous domain u m work prior)
    (raw : kind (byte u m) ≤ 1) : Outcome domain u m work pc prior s := by
  have go := plainHeader ctx link hit raw
  have eq := plainWire prior raw
  split at go
  · rw [if_pos ‹_›] at eq
    exact .inl ⟨eq,go⟩
  rename_i valid
  rw [if_neg valid] at eq
  unfold plainInvalid at valid
  obtain ⟨k,t,regs,path⟩ := go
  have scratch := prepared.scratch u m
  have len : (plainTail u m).size = u 12-used u m := bytes.size _ _ _
  have := ctx.input.range
  have := ctx.frame
  have := ctx.data
  refine .inr ⟨k,t,_,u 11+used u m,plainTail u m,
    .plain (kind (byte u m)) (u 11+width u m) (plainData u m),prior,
    ⟨?_,by omega,by omega,plainStored ctx raw (by omega),retained ctx prev,
      Coded.scratchOutside ctx scratch,fun i lo _ => scratch i (.inr lo),eq⟩,path⟩
  rw [Pending.count,plainData.size]
  refine ⟨regs.toFixed,regs.state,regs.out,regs.limit,regs.count,regs.next,regs.left.trans len.symm,
    by omega,ctx.limit,ctx.input.toStack,by omega,fun i l r => ctx.input.source i (by omega)
      (by omega),?_,fun i l r => ctx.header i l (by omega)⟩
  intro i inside
  rw [scratch.outside ctx.input.space _ (.inr (by omega)),plainTail,bytes.get _ _ _ _ (by omega)]
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
