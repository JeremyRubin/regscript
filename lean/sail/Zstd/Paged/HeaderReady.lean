import Zstd.Paged.HeaderTree

/-! Reading the literal header may fail immediately, or produce an
    installed cursor queue with a known quota. Decoding those symbols
    is separated from establishing the queue. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



open Zstd.LiteralSource

variable {r : Registers} {b : RAM} {newTree : Zstd.Huffman}
  {width : Nat} {ss : List Segment}

theorem installed (h : Coded.Header u m t)
    (done : Coded.Installed domain u m work t r j z a newTree)
    (queue : Emit.Queue domain a (Block.sp u+96) (u 10) work (u 11) (u 11+u 12)
      newTree 0 width ss)
    (agree : wire u m prior = (drain .empty ss).map
      (fun lit => (lit,some newTree,bytes m (t 9) (t 18))))
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+130) j a) : Outcome domain u m work pc prior s := by
  have := h.bounds
  have := bytes.size m (t 9) (t 18)
  have count : remaining ss = t 8 := queue.count.symm.trans done.count
  refine .inr ⟨fuel,j,a,t 9,bytes m (t 9) (t 18),.coded newTree width ss,some newTree,
    ⟨?_,by omega,by omega,?_,done.table,done.outside,done.saved,agree⟩,hit⟩
  · rw [Pending.count,count]
    exact done.sequence
  exact ⟨0,queue⟩

/-- The one- and four-stream setup results use the same postcondition. -/
def Setups :=
  ∀ {domain : Nat → Prop} {u t r : Registers} {m z : RAM} {work pc : Nat} {s : Cpu}
    {prior : Option Zstd.Huffman} {tree : Zstd.Huffman},
    Compressed domain u m work → Coded.Header u m t →
    Coded.Ready domain u m work t r z tree → Coded.Setup domain u m work pc t r z tree s →
    wire u m prior = decode (r 8) (r 19) (bytes m (t 9) (t 18))
      (some (tree,bytes m (r 12) (r 23))) →
    Outcome domain u m work pc prior s

theorem reuse (setup : Setups) (ctx : Compressed domain u m work)
    (hit : Link.AtPC text domain s fuel ZstdPC.block u m) (link : u 1 = address pc)
    (prev : Coded.Previous domain u m work prior) (tag : kind (byte u m) = 3) :
    Outcome domain u m work pc prior s := by
  have run := Coded.priorTree ctx hit link tag prev
  split at run
  · exact .inl ⟨(codedWire prior (by omega : 1 < kind (byte u m))).trans (if_pos ‹_›),run⟩
  rename_i valid
  cases prior with
  | none =>
    refine .inl ⟨?_,run⟩
    rw [codedWire none (by omega),if_neg valid,choose,if_neg (by omega)]
    rfl
  | some tree =>
    obtain ⟨t,r,h,base,len,ready,done⟩ := run
    apply setup ctx h ready done
    rw [atHeader _ h,choose,if_neg (by omega),base,len,
      ready.fields 8 (by decide),ready.fields 19 (by decide)]
    rfl

theorem fresh (setup : Setups) (read : ReadWeightsEq) (ctx : Compressed domain u m work)
    (tag : kind (byte u m) = 2) (h : Coded.Header u m t)
    (done : Coded.Fresh domain u m work pc t treeOf s) :
    Outcome domain u m work pc prior s := by
  have agree := atHeader prior h
  rw [choose,if_pos tag,readTree read] at agree
  unfold Coded.Fresh at done
  cases loaded : Coded.weights m (t 12) (t 23) with
  | none =>
    rw [loaded] at done agree
    exact .inl ⟨agree,done⟩
  | some ws =>
    rw [loaded] at done agree
    rw [Option.bind_some] at agree
    dsimp only at done
    split at done
    · rw [if_pos ‹_›] at agree
      obtain ⟨r,z,base,ready,go⟩ := done
      have left := ready.endsAt
      have endPos := h.bounds
      have start : t 12+treeSize m (t 12) = r 12 := by unfold treeSize; omega
      apply setup ctx h ready go
      rw [ready.fields 8 (by decide),ready.fields 19 (by decide)]
      rw [start,show t 23-treeSize m (t 12) = r 23 by omega] at agree
      exact agree
    rw [if_neg ‹_›] at agree
    exact .inl ⟨agree,done⟩
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
