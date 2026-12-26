import Zstd.Paged.CodedRanks

/-! A newly constructed canonical table yields exactly the same
    stream-entry contract as a reused table. The sequence tables
    occupy the first 5120 bytes of the workspace and remain live. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}

variable {ws : List Nat} {x y q : Registers} {b c d e : RAM} {n : Nat}
  {build : List Nat → Zstd.Huffman}


open LastWeight in
theorem Ranked.ready (rank : Ranked u j x y a c d ws)
    (ctx : Compressed domain u m work) (h : Header u m t)
    (loaded : WeightList domain u t j (codedRAM u m) a ws n work)
    (live : 0 < t 23) (model : Ranks build) (input : Canonical.Input domain y d (full ws) (log ws))
    (sym : Canonical.Symbol y q (full ws) (log ws) (full ws).length)
    (prog : Canonical.Progress y d e (full ws) (full ws) (log ws)) :
    Ready domain u m work t q e (build ws) := by
  have memory := prog.memory (v := fun _ => work) loaded h.state rank.base rank.bins
    rank.same rank.stable input
  have header (i : Nat) (used : i ∈ [8,9,10,13,14,18,19]) : q i = t i := by
    simp at used
    rw [sym.keep i (by simp; omega),rank.same i (by simp; omega),rank.base.keep i (by simp; omega)]
    rcases used with h|h|h|h|h|h|h <;> subst i
    · exact loaded.header 8 (by decide)
    · exact loaded.header 9 (by decide)
    · exact loaded.state
    · exact loaded.output
    · exact loaded.limit
    · exact loaded.header 18 (by decide)
    exact loaded.header 19 (by decide)
  have ptr : q 12 = t 12+1+n := by
    rw [sym.keep 12 (by decide),rank.same 12 (by decide),rank.base.next,loaded.src,loaded.span]
  have len : q 23 = t 23-1-n := by
    rw [sym.keep 23 (by decide),rank.same 23 (by decide),rank.base.left,loaded.len,loaded.span]
  have enough : n ≤ t 23-1 := by rw [← loaded.span,← loaded.len]; exact loaded.input.enough
  have := h.bounds
  have := ctx.above
  have := ctx.dest
  have := ctx.input.top
  have := ctx.frame
  have := rank.fixed.stack
  have := input.hi
  have cap : 2^log ws ≤ 2048 := Nat.pow_le_pow_right (by decide : 0 < 2) input.hi
  have dest : y 20 = work+5120 := by rw [rank.same 20 (by decide),rank.base.work,loaded.workspace]
  refine ⟨sym.keep.fixed rank.fixed,header,by omega,by omega,?_,memory⟩
  rw [model.depth]
  refine ⟨input.lo,input.hi,by omega,ctx.dest,
    fun i l b => ctx.header i l (by omega),fun i l b => ctx.table i (by omega) (by omega),
    ?_,?_,model.cells rank.hist rank.valid loaded.input.small prog.written dest⟩
  · have stored := rank.built.stored
    rw [loaded.state,h.state] at stored
    refine (read_same _ _ ?_).trans stored
    intro i lo hi
    exact prog.stable i (by unfold Canonical.Outside; omega) (.inl (by omega))
  refine (read_same _ _ ?_).trans (state ctx (codedRAM.scratch _ _)).1
  exact fun i l b => memory i (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
