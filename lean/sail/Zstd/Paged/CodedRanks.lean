import Zstd.Paged.CodedLoad
import Zstd.Huffman.Canonical

/-! Histogram and inferred last-weight checks share the rejection
    epilogue. Updating the depth must preserve the prior sequence
    tables, even when the inferred weight fails its parity check. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}

variable {ws : List Nat} {x y q : Registers} {b c d e : RAM} {n : Nat}
  {build : List Nat → Zstd.Huffman}


structure Ranked (u j x y : Registers) (a c d : RAM) (ws : List Nat) : Prop where
  hist : Histogram.valid ws
  valid : LastWeight.valid ws
  base : Histogram.Base j x
  bins : Histogram.Bins j a c ws
  same : LastWeight.Keep x y
  stable : LastWeight.Stable j c d ws
  built : LastWeight.Success j y d ws
  fixed : Fixed u y

open Classical in
theorem check (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (h : Header u m t) (loaded : WeightList domain u t j (codedRAM u m) a ws n work)
    (result : Histogram.Result text domain s ZstdPC.block j a ws) :
    if Histogram.valid ws ∧ LastWeight.valid ws then
      ∃ x y c d k, Ranked u j x y a c d ws ∧ Link.AtPC text domain s k (ZstdPC.block+597) y d
    else Rejected domain u m work pc s := by
  obtain ⟨k,x,c,base,stable,checked⟩ := result
  have safe := base.fixed loaded.toFixed
  have := loaded.stack
  have held : Before u m c :=
    fun i l _ => (stable i (by omega)).trans (loaded.mem i (by omega) (by omega))
  split at checked
  case isFalse bad =>
    rw [if_neg (fun ok => bad ok.1)]
    exact failAt ctx link safe held checked
  rename_i hist
  obtain ⟨bins,total,hit⟩ := checked
  have := ctx.input.top
  have := ctx.frame
  have := ctx.above
  have := ctx.dest
  have := loaded.input.small
  have := loaded.state.trans h.state
  obtain ⟨steps,y,d,same,mem,endPC⟩ := zstdLastWeight hit loaded.input base bins total hist
    (by omega) (by omega)
  have fixed := same.fixed safe
  split at endPC
  · rename_i good
    rw [if_pos ⟨hist,good⟩]
    exact ⟨x,y,c,d,steps,⟨hist,good,base,bins,same,mem,endPC.1,fixed⟩,endPC.2⟩
  rename_i bad
  rw [if_neg (fun ok => bad ok.2)]
  exact failAt ctx link fixed (fun i l log =>
    (mem i (by omega) (by omega) (by omega)).trans (held i l log)) endPC

open LastWeight in
structure Ranks (build : List Nat → Zstd.Huffman) : Prop where
  depth : ∀ ws, (build ws).log = log ws
  complete : ∀ {ws}, Histogram.valid ws → valid ws →
    (∀ w ∈ full ws, w ≤ log ws) ∧ Canonical.rankStart (full ws) (log ws+1) = 2^log ws
  cells : ∀ {ws x z work}, Histogram.valid ws → valid ws → ws.length ≤ 255 →
    Canonical.Written x z (full ws) (full ws) (log ws) → x 20 = work+5120 →
    Emit.CodesAt z work (Zstd.prepareTable (build ws).runs) (log ws)

open LastWeight in
theorem Ranked.input (rank : Ranked u j x y a c d ws)
    (ctx : Compressed domain u m work)
    (loaded : WeightList domain u t j (codedRAM u m) a ws n work)
    (h : Header u m t) (model : Ranks build) :
    Canonical.Input domain y d (full ws) (log ws) := by
  have high : log ws ≤ 11 := (Nat.log2_lt (Nat.ne_of_gt rank.hist.2.1)).mpr rank.hist.2.2
  have cap : 2^log ws ≤ 2048 := Nat.pow_le_pow_right (by decide : 0 < 2) high
  have len : (full ws).length ≤ 256 := by
    have := loaded.input.small
    simp only [full,List.length_append,List.length_cons,List.length_nil]
    omega
  have := loaded.stack
  have := ctx.input.top
  have := ctx.input.fits 2
  have := ctx.above
  have := ctx.dest
  have := ctx.frame
  have := loaded.state.trans h.state
  have eq := (rank.same 2 (by decide)).trans (rank.base.keep 2 (by decide))
  have dest : y 20 = work+5120 := by rw [rank.same 20 (by decide),rank.base.work,loaded.workspace]
  obtain ⟨bound,size⟩ := model.complete rank.hist rank.valid
  refine ⟨?_,len,rank.built.even,rank.built.depth,Nat.zero_lt_succ _,high,bound,size,by omega,
    ?_,?_,?_,?_,by omega,?_,?_⟩
  · rw [rank.same 11 (by decide),rank.base.keep 11 (by decide),loaded.count]
    simp [full]
  · exact fun i lo hi => ctx.input.mapped i (by omega) (by omega)
  · rw [eq]
    exact rank.stable.fullBytes rank.built loaded.input rank.bins (by omega)
  · rw [eq]; exact loaded.input.bins
  · intro i _ lo
    unfold Histogram.slot
    rw [eq]
    exact rank.built.bins i (by omega)
  · unfold Canonical.cell; omega
  exact fun i lo hi => ctx.table i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
