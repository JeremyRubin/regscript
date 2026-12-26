import Zstd.Paged.CodedInstall

/-! A new tree replaces any prior tree, independently of the
    previous block or its representative output position. The only
    external call in this prefix is the FSE reader's table clear. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Coded

open Verifier Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t r v j : Registers} {m a z : RAM}
  {fuel work pc : Nat} {tree : Zstd.Huffman}

variable {ws : List Nat} {x y q : Registers} {b c d e : RAM} {n : Nat}
  {build : List Nat → Zstd.Huffman}


open Classical in
def Fresh (domain : Nat → Prop) (u : Registers) (m : RAM) (work pc : Nat)
    (t : Registers) (build : List Nat → Zstd.Huffman) (s : Cpu) : Prop :=
  match weights m (t 12) (t 23) with
  | none => Rejected domain u m work pc s
  | some ws =>
    if Histogram.valid ws ∧ LastWeight.valid ws then
      ∃ q e, q 12 = t 12+1+span (readLE m 1 (t 12)) ∧
        Ready domain u m work t q e (build ws) ∧ Setup domain u m work pc t q e (build ws) s
    else Rejected domain u m work pc s

theorem finish (ctx : Compressed domain u m work) (link : u 1 = address pc)
    (model : Ranks build) (h : Header u m t)
    (result : Loaded domain u m work pc t (span (readLE m 1 (t 12)))
      (weights m (t 12) (t 23)) s) :
    Fresh domain u m work pc t build s := by
  unfold Fresh
  cases decoded : weights m (t 12) (t 23) with
  | none =>
    rw [decoded] at result
    exact result
  | some ws =>
    have live : 0 < t 23 := by
      by_cases zero : t 23 = 0
      · simp [weights,zero] at decoded
      exact Nat.pos_of_ne_zero zero
    rw [decoded] at result
    obtain ⟨j,a,loaded,histogram⟩ := result
    have checked := check ctx link h loaded histogram
    dsimp only
    split at checked
    · rw [if_pos ‹_›]
      obtain ⟨x,y,c,d,k,rank,path⟩ := checked
      have input := rank.input ctx loaded h model
      obtain ⟨steps,q,e,sym,prog,entry⟩ := zstdCanonical path input
      have ready := rank.ready ctx h loaded live model input sym prog
      refine ⟨q,e,?_,ready,ready.setup ctx h link entry⟩
      rw [sym.keep 12 (by decide),rank.same 12 (by decide),rank.base.next,loaded.src,loaded.span]
    rw [if_neg ‹_›]
    exact checked

theorem freshTree (read : ReadWeights) (model : Ranks build)
    (ctx : Compressed domain u m work) (hit : Link.AtPC text domain s fuel 6833 u m)
    (link : u 1 = address pc) (tag : kind (byte u m) = 2) :
    if invalid u m then Rejected domain u m work pc s
    else ∃ t, Header u m t ∧ Link.ThroughFills text domain (Fresh domain u m work pc t build) s := by
  have parsed := header ctx hit link (by omega)
  split at parsed
  · rw [if_pos ‹_›]
    exact parsed
  rw [if_neg ‹_›]
  obtain ⟨k,t,h,path⟩ := parsed
  exact ⟨t,h,(load read ctx link h path).map (fun _ => finish ctx link model h)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Coded
