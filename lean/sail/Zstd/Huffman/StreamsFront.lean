import Zstd.Huffman.StreamsBack
import Zstd.Huffman.StreamsPrefix

/-! Compose the unrolled jumps. At each boundary the unread size is
    the input size minus the offset of the next stream. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure FourCode (code : List Insn) (start : Nat) : Prop where
  init : PrefixCode code start
  part : ∀ p, PartCode code start p
  jump : ∀ second, JumpCode code start second
  finish : EndCode code start

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

variable {off n : Nat}

private theorem restSize (small : input.size ≤ 131072) (room : off+n ≤ input.size) :
    rv.minus (input.size-off) n = input.size-(off+n) := by
  change sub _ _ = _
  unfold sub
  omega

private theorem FourCode.second (code : FourCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input) (jumps : 6 ≤ input.size)
    (hit : Link.AtPC text domain s fuel (start+458) t a)
    (keep : Keep v t) (same : Stable v m a) (seg : t 11 = (v 8+3)/4)
    (ptr : Part.second.ptr rv t = v 12+off) (rest : t 5 = input.size-off)
    (src : t 12 = v 12) (len : t 16 = Zstd.little input 2 2)
    (live : 0 < Zstd.little input 2 2) (room : off+Zstd.little input 2 2 ≤ input.size) :
    Result text domain s start v m (secondRAM v a input off) := by
  let n := Zstd.little input 2 2
  have := h.size
  have index : Part.second.before rv t = n-1 := by
    rw [Part.before,len]
    exact decrement live (by omega)
  have read := (code.part .second).measure image h keep same hit ptr index live room
  rw [secondRAM,partRAM,if_neg (by omega)]
  split at read
  · rename_i zero
    rw [if_pos zero]
    exact read
  rename_i nz
  rw [if_neg nz]
  obtain ⟨k,r,measured,exit⟩ := read
  obtain ⟨base,pos,sz,remaining⟩ := measured.next
  have kept := keep.trans measured.keep
  have path := (code.jump true).run image h kept same.stored exit jumps
    (base.trans src) measured.bits measured.small
  have tail : r 15 = input.size-(off+n) := by
    rw [remaining,rest,len]
    exact restSize h.size room
  change (if r 15 < Zstd.little input 4 2 ∨ Zstd.little input 4 2 = 0 then _ else _) at path
  rw [tail] at path
  split at path
  · rename_i short
    rw [thirdRAM,partRAM,if_pos short]
    exact path
  obtain ⟨k',u,step,ready⟩ := path
  have addr : Part.third.ptr rv u = v 12+(off+n) := by
    have prev : u 16 = r 16 := step.advance
    rw [Part.ptr,step.ptr,prev,pos,ptr,sz,len]
    exact advance h room
  exact thirdRun (code.part .third) (code.part .last) code.finish image h ready
    (kept.trans step.keep) (same.cursor (slot := 128) (by decide) (by decide))
    (step.segment.trans (measured.segment.trans seg)) addr (step.remaining.trans tail)
    step.length (by omega) (by omega)

private theorem FourCode.first (code : FourCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input) (jumps : 6 ≤ input.size)
    (hit : Link.AtPC text domain s fuel (start+230) t a)
    (state : First v t input) (same : Stable v m a)
    (live : 0 < Zstd.little input 0 2) (room : 6+Zstd.little input 0 2 ≤ input.size) :
    Result text domain s start v m (partRAM v a input 112 6 (Zstd.little input 0 2)
      (fun b p => secondRAM v b input p)) := by
  let n := Zstd.little input 0 2
  have := h.size
  have := h.top
  have ptr : Part.first.ptr rv t = v 12+6 := by
    rw [Part.ptr,state.source]
    exact Nat.mod_eq_of_lt (by omega)
  have index : Part.first.before rv t = n-1 := by
    rw [Part.before,state.length]
    exact decrement live (by omega)
  have read := (code.part .first).measure image h state.keep same hit ptr index live room
  rw [partRAM,if_neg (by omega)]
  split at read
  · rename_i zero
    rw [if_pos zero]
    exact read
  rename_i nz
  rw [if_neg nz]
  obtain ⟨k,r,measured,exit⟩ := read
  obtain ⟨base,pos,sz,remaining⟩ := measured.next
  have kept := state.keep.trans measured.keep
  have path := (code.jump false).run image h kept same.stored exit jumps
    (base.trans state.source) measured.bits measured.small
  have tail : r 5 = input.size-(6+n) := by
    rw [remaining,state.remaining,state.length]
    exact restSize h.size room
  change (if r 5 < Zstd.little input 2 2 ∨ Zstd.little input 2 2 = 0 then _ else _) at path
  rw [tail] at path
  split at path
  · rename_i short
    rw [secondRAM,partRAM,if_pos short]
    exact path
  obtain ⟨k',u,step,ready⟩ := path
  obtain ⟨src,prev⟩ : u 12 = r 12 ∧ u 15 = r 15 := step.advance
  have addr : Part.second.ptr rv u = v 12+(6+n) := by
    rw [Part.ptr,step.ptr,prev,pos,ptr,sz,state.length]
    exact advance h room
  exact code.second image h jumps ready
    (kept.trans step.keep) (same.cursor (slot := 112) (by decide) (by decide))
    (step.segment.trans (measured.segment.trans state.segment)) addr (step.remaining.trans tail)
    (src.trans (base.trans state.source)) step.length (by omega) (by omega)

theorem FourCode.run (code : FourCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+213) v m)
    (h : Input domain v m input) (four : v 19 ≠ 0) :
    Result text domain s start v m (fourRAM v m input) := by
  have ready := code.init.beginSetup image h hit
  rw [if_neg four] at ready
  have path := code.init.four image h ready
  rw [fourRAM]
  split at path
  · rename_i short
    rw [if_pos short]
    exact path
  rename_i enough
  rw [if_neg enough]
  obtain ⟨k,next⟩ := path
  have jump := code.init.firstJump image h (by omega) next
  dsimp only at jump
  split at jump
  · rename_i short
    rw [partRAM,if_pos short]
    exact jump
  obtain ⟨n,r,state,done⟩ := jump
  exact code.first image h (by omega) done state (stableSetup _ _ _) (by omega) (by omega)


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
