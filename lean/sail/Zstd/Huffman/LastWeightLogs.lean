import Zstd.Huffman.LastWeightState
import Zstd.Huffman.LastWeightBits

/-! For a sum or residual of one the decoder uses a constant log.
    All larger admissible values run the corresponding bit count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.LastWeight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {domain : Nat → Prop} {t r u : Registers} {m a : RAM} {ws : List Nat}
  {text : List Nat} {start fuel : Nat} {s : Cpu}

structure Depth (r u : Registers) (ws : List Nat) : Prop where
  keep : Keep r u
  count : u 15 = r 15
  total : u 16 = Histogram.sum ws
  depth : u 17 = log ws
  one : u 5 = 1

theorem GuardCode.depth (code : GuardCode (loadLinked text 0) start)
    (bits : LogCode (loadLinked text 0) (start+342) 16 17 17) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+339) r a) (h : Input domain t r a ws) :
    ∃ k v, Depth r v ws ∧ Link.AtPC text domain s k (start+375) v a := by
  let low := put (put r 5 (rv.plus 0 1)) 17 (rv.plus 0 1)
  have base : Keep r low := by
    intro j free
    simp at free
    simp only [low,put,free,↓reduceIte]
  have guard := code.log rv r
  dsimp only at guard
  rw [show put (put r 5 (rv.plus 0 1)) 17 (rv.plus 0 1) 5 = 1 from rfl,h.total] at guard
  split at guard
  · next small =>
    have := h.accepted.2.1
    have val : LastWeight.log ws = 1 := by
      rw [LastWeight.log,show Histogram.sum ws = 1 by omega]
      rfl
    exact ⟨_,low,⟨base,rfl,h.total,val.symm,rfl⟩,hit.then_tail image (by decide) guard⟩
  next large =>
    have go := hit.then_tail image (by decide) guard
    have count : low 16 = Histogram.sum ws := h.total
    obtain ⟨v,depth,keep,step⟩ := bits.run (t := low) image go (.inl ⟨rfl,rfl,rfl⟩)
      (by change 2 ≤ low 16; omega) (by rw [count]; exact h.accepted.2.2)
    rw [count] at depth
    refine ⟨_,v,⟨?_,keep 15 (by decide),(keep 16 (by decide)).trans count,depth,
      keep 5 (by decide)⟩,step⟩
    exact base.trans (fun j free => keep j (by simp at free; simp; omega))

theorem GuardCode.choose (code : GuardCode (loadLinked text 0) start)
    (bits : LogCode (loadLinked text 0) (start+551) 5 6 5) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+381) u m) (h : Input domain t r a ws)
    (prev : Keep r u) (count : u 15 = r 15) (depth : u 17 = LastWeight.log ws)
    (space : u 5 = gap ws) :
    ∃ k v, Chosen r v ws ∧ Link.AtPC text domain s k (start+584) v m := by
  let low := put u 16 (rv.plus 0 2)
  have base : Keep r low := by
    intro j free
    have ne : j ≠ 16 := by simp at free; omega
    rw [show low j = u j from if_neg ne,prev j free]
  have guard := code.weight rv u
  dsimp only at guard
  rw [space,show put u 16 (rv.plus 0 2) 16 = 2 from rfl] at guard
  split at guard
  · next large =>
    have go := hit.then_tail image (by decide) guard
    have size : low 5 = gap ws := space
    obtain ⟨v,val,keep,step⟩ := bits.run (t := low) image go (.inr ⟨rfl,rfl,rfl⟩)
      (by rw [size]; exact large) (by rw [size]; exact h.space.2)
    rw [size] at val
    refine ⟨_,v,⟨?_,(keep 15 (by decide)).trans count,(keep 17 (by decide)).trans depth,
      val,keep 16 (by decide)⟩,step⟩
    exact base.trans (fun j free => keep j (by simp at free; simp; omega))
  next small =>
    have go := hit.then_tail image (by decide) guard
    have := h.space.1
    have val : last ws = 1 := by rw [last,show gap ws = 1 by omega]; rfl
    refine ⟨_,put low 5 (rv.plus 0 1),⟨?_,count,depth,val.symm,rfl⟩,
      go.then_tail image (by decide) (code.single rv _)⟩
    intro j free
    have ne : j ≠ 5 := by simp at free; omega
    rw [put,if_neg ne,base j free]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.LastWeight
