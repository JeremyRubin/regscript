import Zstd.Paged.CodedWeights

/-! The FSE substream is confined to the declared prefix. Neither
    the current tree nor the sequence history needs to be empty. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}


variable {b : Nat}

private theorem reply (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (h : Header u m t) (desc : WeightHeader t r b work) (small : b < 128)
    (enough : b ≤ t 23-1)
    (back : Started domain u r (codedRAM u m) (start (bytes m (t 12+1) b)) s) :
    Loaded domain u m work pc t b ((start (bytes m (t 12+1) b)).bind weightLoop) s := by
  obtain ⟨k,v,a,kept,phase⟩ := back
  have preserved : Before u m a :=
    fun i lo _ => kept.outside i (by omega) (by omega) (by omega)
  cases outcome : start (bytes m (t 12+1) b) with
  | none =>
    rw [outcome] at phase
    exact failAt ctx link kept.toFixed preserved phase
  | some stage =>
    obtain ⟨table,rest,left⟩ := stage
    rw [outcome] at phase
    obtain ⟨ready,valid,marker,fit,data,pos,width,depth,shift,hit⟩ := phase
    have count : r 21 = b := desc.byte.trans (if_pos small)
    have := ctx.dest
    have := ctx.frame
    have := ctx.data
    have := desc.data
    have := desc.remaining
    have := h.bounds
    have live := ready.short
    have run := Weights.run hit ctx.input kept ready valid marker fit data pos width depth shift
      (by rw [desc.workspace]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    change Weights.Result domain u r a s (weightLoop (table,rest,left)) at run
    rw [Option.bind_some]
    cases weights : weightLoop (table,rest,left) with
    | none =>
      rw [weights] at run
      obtain ⟨_,j,d,fixed,stable,stop⟩ := run
      exact failAt ctx link fixed.toFixed
        (fun i l h => (stable i (by omega)).trans (preserved i l h)) stop
    | some ws =>
      rw [weights] at run
      obtain ⟨_,j,d,fin,path⟩ := run
      exact ⟨j,d,WeightList.fse (v := fun _ => work) desc small kept fin,
        zstdHistogramCleared path fin.histogram fin.cleared⟩

theorem compressed (read : ReadWeights) (ctx : Compressed domain u m work)
    (link : u 1 = address pc) (h : Header u m t) (live : 0 < t 23)
    (desc : WeightHeader t r b work) (small : b < 128)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+85) r (codedRAM u m)) :
    Link.ThroughFills text domain (Loaded domain u m work pc t b
      (if t 23-1 < b then none else (start (bytes m (t 12+1) b)).bind weightLoop)) s := by
  have check := zstdWeightFseCheck hit desc.byte small
  have fixed := desc.fixed h.toFixed
  have count : r 21 = b := desc.byte.trans (if_pos small)
  have := h.bounds
  have := desc.remaining
  have := desc.data
  have := ctx.frame
  have := ctx.data
  split at check
  · rw [if_pos (by omega)]
    exact .done (reject ctx link fixed (codedRAM.scratch _ _) check)
  rw [if_neg (by omega)]
  have call := read check ctx.input fixed ctx.room ctx.stack (by omega)
    (by omega) (by omega) (by omega)
  have exactBytes : weightInput r (codedRAM u m) = bytes m (t 12+1) b := by
    unfold weightInput bytes
    rw [count,desc.data]
    congr 2
    funext i
    exact (codedRAM.scratch u m).outside ctx.input.space _ (.inr (by omega))
  rw [exactBytes] at call
  exact call.map (fun _ => reply ctx link h desc small (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
