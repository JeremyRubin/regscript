import Zstd.Huffman.SequenceCount
import Zstd.Huffman.SequenceWire
import Zstd.Sequence.StatesBits

/-! The linked count guard compares count minus one with the room
    for minimum-length matches. The unsigned subtraction rejects zero. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure HasMode (u t : Registers) (input : ByteArray) (base n : Nat) : Prop
    extends Fixed u t where
  state : t 10 = u 10
  out : t 13 = u 13
  room : t 27 = u 14-n
  modes : t 20 = base+width input
  left : t 18 = input.size-width input
  count : t 26 = number input

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u v t r : Registers}
  {a : RAM} {input : ByteArray} {base n count start table emit fuel : Nat}

private theorem thirds (x : Nat) (small : x ≤ 131072) :
    rv.right (rv.mulHigh (rv.left x 32)
      (rv.left (rv.plus 0xffffffffaaaab000 (2^64-0x555)) 32)) 33 = x/3 := by
  rw [show rv.left (rv.plus 0xffffffffaaaab000 (2^64-0x555)) 32 = 0xaaaaaaab00000000 from rfl]
  change mulhu (slli x 32) _ >>> 33 = _
  rw [Nat.shiftRight_eq_div_pow,mulhu,slli,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem roomValues (op : Alu) (t : Registers) :
    countRoom op t 12 = op.plus (t 26) (2^64-1) ∧
    countRoom op t 11 = op.right (op.mulHigh (op.left (op.subWord (t 14) (t 15)) 32)
      (op.left (op.plus 0xffffffffaaaab000 (2^64-0x555)) 32)) 33 ∧
    countRoom op t 27 = op.subWord (t 14) (t 15) := ⟨rfl,rfl,rfl⟩

private theorem checked (h : Entry domain u v a input base n) (regs : Counted u t input base n) :
    HasMode u (countRoom rv t) input base n ∧
    (countRoom rv t 12 ≥ countRoom rv t 11 ↔
      number input = 0 ∨ (u 14-n)/3 < number input) := by
  have := h.small
  have room : rv.subWord (t 14) (t 15) = u 14-n := by
    rw [regs.limit,regs.literals,wordDifference h.within (by omega)]
  have bound : u 14-n ≤ 131072 := by omega
  have kept : Fixed u (countRoom rv t) := by
    refine ⟨regs.stack,?_⟩
    intro i q ne free
    have other : i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 27 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [countRoom,put,other,↓reduceIte]
    exact regs.kept i q ne free
  obtain ⟨x,y,space⟩ := roomValues rv t
  refine ⟨⟨kept,regs.state,regs.out,space.trans room,regs.modes,regs.left,regs.count⟩,?_⟩
  rw [x,y,regs.count,room,thirds _ bound]
  have := number.bound input
  change add _ _ ≥ _ ↔ _
  unfold add
  omega

theorem checkRoom (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : Counted u t input base n) (hit : Link.AtPC text domain s fuel (start+139) t a) :
    if input.size ≤ width input ∨ number input = 0 ∨ (u 14-n)/3 < number input then
      Reject text domain s start u a input base
    else ∃ k r, HasMode u r input base n ∧ Link.AtPC text domain s k (start+149) r a := by
  obtain ⟨next,test⟩ := checked h regs
  have step := code.room rv t
  dsimp only at step
  by_cases bad : number input = 0 ∨ (u 14-n)/3 < number input
  · rw [if_pos (test.mpr bad)] at step
    rw [if_pos (.inr bad)]
    exact ⟨_,_,a,next.toFixed,.inl rfl,.inl (hit.then_tail image (by decide) step)⟩
  rw [if_neg (fun h => bad (test.mp h))] at step
  have go := hit.then_tail image (by decide) step
  have last := code.empty rv (countRoom rv t)
  rw [next.left] at last
  split at last
  · rw [if_pos (by omega)]
    exact ⟨_,_,a,next.toFixed,.inl rfl,.inl (go.then_tail image (by decide) last)⟩
  rw [if_neg (by omega)]
  exact ⟨_,_,next,go.then_tail image (by decide) last⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
