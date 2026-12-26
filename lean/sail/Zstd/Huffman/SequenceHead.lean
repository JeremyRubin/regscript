import Zstd.Huffman.SequenceState

/-! Read the count byte after either literal representation. A zero
    byte must be the only remaining byte in the block. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Base (u t : Registers) (base n : Nat) : Prop extends Fixed u t where
  state : t 10 = u 10
  out : t 13 = u 13
  limit : t 14 = u 14
  literals : t 15 = n
  head : t 9 = base

structure Head (u t : Registers) (input : ByteArray) (base n : Nat) : Prop
    extends Base u t base n where
  left : t 18 = input.size-1
  byte : t 26 = Zstd.byteAt input 0

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u v t r : Registers}
  {a : RAM} {input : ByteArray} {base n count start table emit fuel : Nat}

theorem Base.keep (h : Base u t base n)
    (same : ∀ i, i ∉ [11,12,18,20,26] → r i = t i) : Base u r base n := by
  refine ⟨⟨(same 2 (by decide)).trans h.stack,?_⟩,(same 10 (by decide)).trans h.state,
    (same 13 (by decide)).trans h.out,(same 14 (by decide)).trans h.limit,
    (same 15 (by decide)).trans h.literals,(same 9 (by decide)).trans h.head⟩
  intro i quiet ne free
  refine (same i ?_).trans (h.kept i quiet ne free)
  simp [volatile] at quiet
  simp [slots] at free
  simp
  omega

private theorem countValues (op : Alu) (v : Registers) (x : Nat) :
    let t := Block.count op v x
    t 15 = op.addWord (v 8) 0 ∧ t 18 = op.plus (v 18) (2^64-1) := ⟨rfl,rfl⟩

theorem readHead (code : SequenceCode (loadLinked text 0) start emit)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (hit : Link.AtPC text domain s fuel (start+131) v a) (live : 0 < input.size) :
    ∃ t, Head u t input base n ∧ Link.AtPC text domain s (fuel+4)
      (if Zstd.byteAt input 0 = 0 then start+242 else start+135) t a := by
  have := h.top
  have := h.within
  have := h.small
  let x := Zstd.byteAt input 0
  obtain ⟨lit,left⟩ := countValues rv v x
  have hold : Fixed u (Block.count rv v x) :=
    ((h.toFixed.put (i := 26) (by decide) (by decide) x).put
      (i := 15) (by decide) (by decide) _).put (i := 18) (by decide) (by decide) _
  refine ⟨_,⟨⟨hold,h.state,h.out,h.limit,lit.trans ?_,h.next⟩,left.trans ?_,rfl⟩,?_⟩
  · rw [h.literals]
    change addw n 0 = _
    rw [addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]
    rfl
  · rw [h.left]
    change add _ _ = _
    unfold add
    omega
  obtain ⟨covered,read⟩ := h.load 0 live
  apply hit.then_segment image (by decide)
  rw [code.head,h.next,show rv.plus base 0 = base+0 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load covered read ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem emitReady (code : SequenceCode (loadLinked text 0) start emit)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : Head u t input base n)
    (hit : Link.AtPC text domain s fuel (start+245) t a) :
    ∃ r, Emit u r n start ∧ Link.AtPC text domain s (fuel+5) emit r a := by
  have := h.layout.top
  have := h.layout.fits 2
  have := h.within
  have := h.small
  have prepare := code.args rv t
  rw [regs.stack,regs.out,regs.literals,
    show rv.plus (sp u) 96 = sp u+96 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 13) 0 = u 13 from Nat.mod_eq_of_lt (h.layout.fits 13),
    show rv.plus n 0 = n from Nat.mod_eq_of_lt (by omega)] at prepare
  have args := hit.then_tail image (by decide) prepare
  have call := args.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨_,?_,call⟩
  refine ⟨?_,rfl,regs.state,rfl,rfl,rfl⟩
  exact (((regs.toFixed.put (i := 12) (by decide) (by decide) _).put
    (i := 11) (by decide) (by decide) _).put (i := 13) (by decide) (by decide) _).put
      (i := 1) (by decide) (by decide) _

theorem zero (code : SequenceCode (loadLinked text 0) start emit)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : Head u t input base n) (live : 0 < input.size)
    (hit : Link.AtPC text domain s fuel (start+242) t a) :
    Result text domain s start emit table u a input base n
      (if input.size = 1 ∧ 0 < n then some none else none) := by
  have step := code.trailing rv t
  dsimp only at step
  rw [regs.left,show rv.plus 0 0 = 0 from rfl] at step
  have saved : Head u (put t 11 0) input base n :=
    ⟨regs.toBase.keep (by intro i free; exact if_neg (by simp at free; omega)),
      regs.left,regs.byte⟩
  split at step
  · rw [if_neg (by omega)]
    exact ⟨_,_,a,saved.toFixed,.inl rfl,.inr ⟨rfl,hit.then_tail image (by decide) step⟩⟩
  have next := hit.then_tail image (by decide) step
  have check := code.zero rv (put t 11 0)
  rw [saved.literals] at check
  split at check
  · rw [if_neg (by omega)]
    exact ⟨_,_,a,saved.toFixed,.inl rfl,.inr ⟨rfl,next.then_tail image (by decide) check⟩⟩
  rw [if_pos (by omega)]
  obtain ⟨r,call,done⟩ := emitReady code image h saved (next.then_tail image (by decide) check)
  exact ⟨_,r,call,done⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
