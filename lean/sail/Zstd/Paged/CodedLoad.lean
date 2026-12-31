import Zstd.Paged.CodedFse

/-! The packed representation contributes two weights per byte,
    high nibble first. Both alternatives join at the same histogram. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}


variable {b : Nat}

private theorem packed (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (h : Header u m t) (live : 0 < t 23) (desc : WeightHeader t r b work)
    (high : 128 ≤ b) (small : b < 256)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+281) r (codedRAM u m)) :
    let n := b-127
    Loaded domain u m work pc t ((n+1)/2)
      (if t 23-1 < (n+1)/2 then none else
        some ((List.range n).map (Nibbles.weight m (t 12+1)))) s := by
  have result := zstdNibbles hit desc.byte high small
    (desc.layout (v := fun _ => work) ctx.input h.toCodedSizes live small)
  have fixed := desc.fixed h.toFixed
  have := desc.remaining
  unfold Nibbles.Result at result
  dsimp only at result ⊢
  split at result
  · rw [if_pos (by omega)]
    obtain ⟨j,_,_,_,kept,fail⟩ := result
    have safe : Fixed u j := by
      refine ⟨(kept 2 (by decide)).trans fixed.stack,?_⟩
      intro i quiet other free
      refine (kept i ?_).trans (fixed.kept i quiet other free)
      simp [volatile] at quiet
      simp [Block.slots] at free
      simp
      omega
    exact reject ctx link safe (codedRAM.scratch _ _) fail
  rw [if_neg (by omega)]
  obtain ⟨j,state,_,_,path⟩ := result
  have := ctx.dest
  have input := state.histogram (m := codedRAM u m) (v := fun _ => work)
    ctx.input h.toCodedSizes desc live (by omega) (by omega) (by omega) (by omega)
  have list := WeightList.packed (v := fun _ => work) h.toCodedSizes desc state (by omega) input
  have eq : (List.range (b-127)).map (Nibbles.weight m (t 12+1)) =
      Nibbles.values r (codedRAM u m) (b-127) := by
    have := ctx.frame
    have := ctx.data
    have := h.bounds
    unfold Nibbles.values
    apply List.map_congr_left
    intro i _
    rw [desc.data,Nibbles.weight,Nibbles.weight,
      (codedRAM.scratch u m).outside ctx.input.space _ (.inr (by omega))]
  rw [eq]
  exact ⟨j,_,list,zstdHistogram path input⟩

theorem load (read : ReadWeights) (ctx : Compressed domain u m work)
    (link : u 1 = address pc) (h : Header u m t)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+79) t (codedRAM u m)) :
    Link.ThroughFills text domain (Loaded domain u m work pc t
      (span (readLE m 1 (t 12))) (weights m (t 12) (t 23))) s := by
  have scratch := codedRAM.scratch u m
  unfold weights
  dsimp only
  by_cases empty : t 23 = 0
  · rw [if_pos empty]
    exact .done (reject ctx link h.toFixed scratch (zstdWeightEmpty hit empty))
  rw [if_neg empty]
  have live := Nat.pos_of_ne_zero empty
  have := h.bounds
  have := ctx.input.range
  have := ctx.frame
  have := ctx.data
  have := h.state
  have tag : readLE (codedRAM u m) 1 (t 12) = readLE m 1 (t 12) :=
    read_same _ _ (fun i l _ => scratch.outside ctx.input.space i (.inr (by omega)))
  obtain ⟨r,desc,path⟩ := zstdWeightHeader hit live (by omega)
    (fun i l b => ctx.input.source i (by omega) (by omega)) (by omega)
    (fun i l b => ctx.header i (by omega) (by omega)) tag
    (show readLE (codedRAM u m) 8 (t 10) = work by rw [h.state]; exact (state ctx scratch).1)
  split at path
  · rename_i small
    rw [if_pos small,span,if_pos small]
    exact compressed read ctx link h live desc small path
  rename_i high
  rw [if_neg high,span,if_neg high]
  have small : readLE m 1 (t 12) < 256 := read_fits _ 1 _
  exact .done (packed ctx link h live desc (Nat.le_of_not_gt high) small path)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
