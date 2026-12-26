import Zstd.Huffman.StreamsState

/-! The store of the stream index precedes the format test. Short
    jump tables return directly with a1 zero, while other errors
    take the shared block rejection path. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

theorem PrefixCode.beginSetup (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (hit : Link.AtPC text domain s fuel (start+213) v m) :
    Link.AtPC text domain s (fuel+2) (if v 19 = 0 then start+268 else start+215) v (clear v m) := by
  apply hit.then_segment image (by decide)
  rw [code.dispatch,h.addr 176 (by decide)]
  refine Link.Reaches.store (show rv.low 0 = 0 from rfl) ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem PrefixCode.singleSetup (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (hit : Link.AtPC text domain s fuel (start+268) v (clear v m)) :
    Link.AtPC text domain s (fuel+3) (if input.size = 0 then start+502 else start+271)
      v (setup v m (v 8)) := by
  have := h.count
  have low : rv.low (v 8) = v 8 := Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.single,h.addr 180 (by decide),h.addr 184 (by decide),h.length]
  iterate 2 refine Link.Reaches.store low ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem PrefixCode.four (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (hit : Link.AtPC text domain s fuel (start+215) v (clear v m)) :
    if v 8 < 6 ∨ input.size < 6 then Reject text domain s start v m
    else ∃ k, Link.AtPC text domain s k (start+219) (splitCount rv v) (clear v m) := by
  have check := code.count rv v
  dsimp only at check
  have six : splitCount rv v 15 = 6 := rfl
  have kept : Keep v (splitCount rv v) := by
    intro j free
    simp at free
    simp only [splitCount,put,free,↓reduceIte]
  rw [six] at check
  by_cases short : v 8 < 6
  · rw [if_pos short] at check
    rw [if_pos (.inl short)]
    exact ⟨_,_,_,kept,stableClear v m,.inr ⟨rfl,hit.then_tail image (by decide) check⟩⟩
  rw [if_neg short] at check
  have next := hit.then_tail image (by decide) check
  have len := code.size rv (splitCount rv v)
  rw [six,show splitCount rv v 23 = v 23 from rfl,h.length] at len
  by_cases tiny : input.size < 6
  · rw [if_pos tiny] at len
    rw [if_pos (.inr tiny)]
    exact ⟨_,_,_,kept,stableClear v m,.inr ⟨rfl,next.then_tail image (by decide) len⟩⟩
  rw [if_neg tiny] at len
  rw [if_neg (by omega)]
  exact ⟨_,next.then_tail image (by decide) len⟩

private theorem jumpRegs (op : Alu) (v : Registers) (lo hi : Nat) :
    let r := jump op (splitCount op v) lo hi
    Keep v r ∧ r 12 = v 12 ∧ r 15 = op.join (op.left hi 8) lo ∧
      r 23 = op.plus (v 23) (2^64-6) ∧ r 11 = op.right (op.plus (v 8) 3) 2 := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  intro j free
  simp at free
  simp only [jump,splitCount,put,free,↓reduceIte]

private theorem jumpState (h : Input domain v m input) (room : 6 ≤ input.size) :
    First v (jump rv (splitCount rv v) (Zstd.byteAt input 0) (Zstd.byteAt input 1)) input := by
  obtain ⟨keep,source,len,left,seg⟩ := jumpRegs rv v (Zstd.byteAt input 0) (Zstd.byteAt input 1)
  refine ⟨keep,source,len.trans (joined input 0),left.trans ?_,seg.trans ?_⟩
  · have := h.size
    change add _ _ = _
    rw [h.length,add]
    omega
  have := h.count
  rw [show rv.plus (v 8) 3 = v 8+3 from Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow _ 2

theorem PrefixCode.firstJump (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input) (room : 6 ≤ input.size)
    (hit : Link.AtPC text domain s fuel (start+219) (splitCount rv v) (clear v m)) :
    let n := Zstd.little input 0 2
    if input.size-6 < n ∨ n = 0 then Reject text domain s start v m
    else ∃ k t, First v t input ∧ Link.AtPC text domain s k (start+230) t
      (setup v m ((v 8+3)/4)) := by
  intro n
  let t := jump rv (splitCount rv v) (Zstd.byteAt input 0) (Zstd.byteAt input 1)
  have state : First v t input := jumpState h room
  have := h.top
  have := h.count
  have low : rv.low (t 11) = (v 8+3)/4 := by
    rw [state.segment]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨a,lo⟩ := h.read (stableClear v m) 0 (by omega)
  obtain ⟨b,hi⟩ := h.read (stableClear v m) 1 (by omega)
  have path : Link.AtPC text domain s (fuel+10)
      (if input.size-6 < n then start+502 else start+229) t (setup v m ((v 8+3)/4)) := by
    apply hit.then_segment image (by decide)
    rw [code.first,show splitCount rv v 12 = v 12 from rfl,show splitCount rv v 2 = v 2 from rfl,
      h.addr 180 (by decide),h.addr 184 (by decide),
      show rv.plus (v 12) 0 = v 12+0 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 1 = v 12+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load a lo (Link.Reaches.load b hi ?_)
    iterate 2 refine Link.Reaches.store low ?_
    rw [show jump rv (splitCount rv v) (Zstd.byteAt input 0) (Zstd.byteAt input 1) = t from rfl,
      state.remaining,state.length,show Zstd.little input 0 2 = n from rfl]
    by_cases short : input.size-6 < n
    · rw [if_pos short,if_pos short]; exact Link.Reaches.tail _ _ _ _
    rw [if_neg short,if_neg short]; exact Link.Reaches.tail _ _ _ _
  by_cases short : input.size-6 < n
  · rw [if_pos short] at path
    rw [if_pos (.inl short)]
    exact ⟨_,_,_,state.keep,stableSetup _ _ _,.inl path⟩
  rw [if_neg short] at path
  have test := code.live rv t
  rw [state.length,show Zstd.little input 0 2 = n from rfl] at test
  by_cases empty : n = 0
  · rw [if_pos empty] at test
    rw [if_pos (.inr empty)]
    exact ⟨_,_,_,state.keep,stableSetup _ _ _,.inl (path.then_tail image (by decide) test)⟩
  rw [if_neg empty] at test
  rw [if_neg (by omega)]
  exact ⟨_,t,state,path.then_tail image (by decide) test⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
