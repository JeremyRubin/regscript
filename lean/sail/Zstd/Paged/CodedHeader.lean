import Zstd.Paged.CodedState

/-! Reject malformed header sizes before inspecting a previous
    tree. The kind-three entry succeeds precisely when its incoming
    log is nonzero. It never reads a fresh weight description. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}


def invalid (u : Registers) (m : RAM) :=
  u 12 < codedWidth (byte u m) ∨ decodedSize u m = 0 ∨
    u 14 < decodedSize u m ∨ codedLeft u m < encodedSize u m

instance (u : Registers) (m : RAM) : Decidable (invalid u m) := by
  unfold invalid
  infer_instance

theorem header (ctx : Compressed domain u m work) (hit : Link.AtPC text domain s fuel ZstdPC.block u m)
    (link : u 1 = address pc) (coded : 1 < kind (byte u m)) :
    if invalid u m then Rejected domain u m work pc s
    else ∃ k t, Header u m t ∧ Link.AtPC text domain s k
      (if kind (byte u m) = 2 then ZstdPC.block+79 else ZstdPC.block+211) t (codedRAM u m) := by
  by_cases short : u 12 < codedWidth (byte u m)
  · rw [if_pos (show invalid u m from Or.inl short)]
    by_cases empty : u 12 = 0
    · obtain ⟨t,same,zero,path⟩ := zstd_block_entry.emptyInput verifier_image hit link
        (ctx.input.fits 1) empty
      exact ⟨_,t,m,same,zero,fun _ _ _ _ => rfl,path⟩
    obtain ⟨t,same,zero,path⟩ := zstd_block_entry.truncated zstd_block_return verifier_image hit
      ctx.input link empty (by rw [headerBytes,if_pos coded]; exact short)
    exact ⟨_,t,_,same,zero,scratchOutside ctx (tagMem.scratch u m),path⟩
  have enough := Nat.le_of_not_gt short
  obtain ⟨t,first,path⟩ := zstdCodedHeader hit ctx.input coded enough
  have seen := zstdSizes path ctx.input first enough
  split at seen
  · rename_i bad
    rw [if_pos (show invalid u m from Or.inr bad)]
    obtain ⟨r,fixed,failed⟩ := seen
    exact reject ctx link fixed (codedCountRAM.scratch _ _) failed
  rename_i good
  rw [if_neg (show ¬ invalid u m from not_or_intro short good)]
  obtain ⟨r,sizes,checked⟩ := seen
  exact ⟨_,r,⟨sizes,enough,coded⟩,checked⟩

theorem reuse (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (h : Header u m t) (hit : Link.AtPC text domain s fuel (ZstdPC.block+211) t (codedRAM u m))
    {prior : Option Zstd.Huffman} (prev : Previous domain u m work prior) :
    match prior with
    | none => Rejected domain u m work pc s
    | some tree => ∃ k r, r 12 = t 12 ∧ r 23 = t 23 ∧ Ready domain u m work t r (codedRAM u m) tree ∧
        Link.AtPC text domain s k (ZstdPC.block+213) r (codedRAM u m) := by
  have scratch := codedRAM.scratch u m
  have depth := (state ctx scratch).2
  have := ctx.above
  have := ctx.dest
  have := ctx.frame
  have fits : t 10+8 < 2^64 := by rw [h.state]; omega
  have mapped : Mapped domain 4 (t 10+8) := by
    rw [h.state]
    exact fun i l b => ctx.header i (by omega) (by omega)
  cases prior with
  | none =>
    have stop := zstdNoTree hit fits mapped (by rw [h.state,depth]; exact prev)
    obtain ⟨v,held,zero,path⟩ := zstd_block_return.finish verifier_image ctx.input.toStack
      link stop (h.toFixed.keep (Preserved.put_reg _ 11 _ rfl)) (show 0 < 2^64 by decide)
      (fun i lo _ => scratch i (.inr lo))
    exact ⟨_,v,_,held,zero,scratchOutside ctx scratch,path⟩
  | some tree =>
    change Emit.CodeTable domain m (u 10) work (Zstd.prepareTable tree.runs) tree.log at prev
    have table : Emit.CodeTable domain (codedRAM u m) (u 10) work
        (Zstd.prepareTable tree.runs) tree.log :=
      prev.same (fun i l b => scratch.outside ctx.input.space i (.inr (by omega)))
        (fun i l b => scratch.outside ctx.input.space i (.inr (by omega)))
    refine ⟨fuel+2,put t 11 tree.log,rfl,rfl,⟨h.toFixed.keep (Preserved.put_reg _ 11 _ rfl),?_,
      Nat.le_refl _,h.bounds.2.1,table,fun _ _ _ _ _ => rfl⟩,?_⟩
    · intro i mem
      exact if_neg (by simp at mem; omega)
    apply hit.then_segment verifier_image (by decide)
    rw [← Verifier.code,zstd_weights.tree,show rv.plus (t 10) 8 = t 10+8 from Nat.mod_eq_of_lt fits]
    refine Link.Reaches.load mapped (show readLE (codedRAM u m) 4 (t 10+8) = tree.log by
      rw [h.state,table.depth]) ?_
    dsimp only
    have signed : rv.signed 32 tree.log = tree.log := if_pos (by have := table.short; omega)
    rw [signed,show put t 11 tree.log 11 = tree.log from rfl,if_neg (Nat.ne_of_gt table.positive)]
    exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
