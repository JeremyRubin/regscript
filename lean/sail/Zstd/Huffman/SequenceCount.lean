import Zstd.Huffman.SequenceExtra

namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000


variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u v t r : Registers}
  {a : RAM} {input : ByteArray} {base n count start table emit fuel : Nat}

private theorem highBit (x : Nat) (small : x < 256) :
    rv.signedKey (rv.left x 56) < rv.signedKey 0 ↔ 128 ≤ x :=
  (show ∀ k : Fin 256, rv.signedKey (rv.left k.val 56) < rv.signedKey 0 ↔ 128 ≤ k.val by
    decide +kernel) ⟨x,small⟩

private theorem sizeStep (op : Alu) (t : Registers) :
    countSize op t 20 = op.plus (op.ltU (op.plus (t 26) (2^64-255)) 1) 1 := rfl

private theorem nextValues (op : Alu) (t : Registers) :
    countNext op t 20 = op.plus (t 11) (t 20) ∧ countNext op t 18 = op.minus (t 18) (t 20) :=
  ⟨rfl,rfl⟩

private theorem nextKept (op : Alu) (t : Registers) :
    countNext op t 26 = t 26 ∧ countNext op t 11 = t 11 := ⟨rfl,rfl⟩

private theorem readExtra (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n) {c : Registers}
    (stable : Base u c base n) (first : c 26 = Zstd.byteAt input 0)
    (ptr : c 11 = base+1) (left : c 18 = input.size-1)
    (size : c 20+1 = width input) (wide : 128 ≤ Zstd.byteAt input 0)
    (enough : width input ≤ input.size)
    (more : Link.AtPC text domain s fuel (start+256) c a) :
    ∃ k r, Counted u r input base n ∧ Link.AtPC text domain s k (start+139) r a := by
  have := h.top
  have route := code.next rv c
  dsimp only at route
  rw [first,show rv.plus 0 255 = 255 from rfl] at route
  have ready : Link.AtPC text domain s (fuel+4)
      (if Zstd.byteAt input 0 ≠ 255 then start+385 else start+260) (countNext rv c) a := by
    apply more.then_segment image (by decide)
    rw [route]
    split <;> exact Link.Reaches.tail _ _ _ _
  refine extended (t := countNext rv c) code image h (stable.keep ?_) (by omega)
    ((nextKept rv c).1.trans first) ((nextKept rv c).2.trans ptr) ?_ ?_ (by omega) ready
  · intro i free
    simp at free
    simp only [countNext,put,free,↓reduceIte]
  · rw [(nextValues rv c).1,ptr]
    change add _ _ = _
    unfold add
    omega
  rw [(nextValues rv c).2,left]
  change sub _ _ = _
  unfold sub
  omega

private theorem long (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n) {b : Registers}
    (keep : Base u b base n) (head : b 26 = Zstd.byteAt input 0)
    (data : b 11 = base+1) (rem : b 18 = input.size-1)
    (live : 0 < input.size) (short : ¬ Zstd.byteAt input 0 < 128)
    (next : Link.AtPC text domain s fuel (start+252) b a) :
    if input.size < width input then Reject text domain s start u a input base
    else ∃ k r, Counted u r input base n ∧ Link.AtPC text domain s k (start+139) r a := by
  have byte : Zstd.byteAt input 0 < 256 := UInt8.toNat_lt _
  let c := countSize rv b
  have stable : Base u c base n := keep.keep (by
    intro i free; simp at free; simp only [c,countSize,put,free,↓reduceIte])
  have first : c 26 = Zstd.byteAt input 0 := head
  have ptr : c 11 = base+1 := data
  have left : c 18 = input.size-1 := rem
  have size : c 20+1 = width input := by
    rw [show c 20 = _ from sizeStep rv b,show b 26 = Zstd.byteAt input 0 from head]
    simp only [width,if_neg short,rv,add,sltu]
    split <;> split <;> omega
  have check := code.size rv b
  dsimp only at check
  change runSegment (loadLinked text 0) rv 4 (start+252) b = if c 18 < c 20 then
    .tail (address (start+502)) c else .tail (address (start+256)) c at check
  split
  · rw [if_pos (by omega)] at check
    exact ⟨_,_,a,stable.toFixed,.inl rfl,.inl (next.then_tail image (by decide) check)⟩
  rw [if_neg (by omega)] at check
  have more := next.then_tail image (by decide) check
  exact readExtra code image h stable first ptr left size (by omega) (by omega) more

private theorem startValues (op : Alu) (t : Registers) :
    countStart op t 11 = op.plus (t 9) 1 ∧ countStart op t 12 = op.left (t 26) 56 := ⟨rfl,rfl⟩

theorem parse (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : Head u t input base n) (live : 0 < input.size)
    (hit : Link.AtPC text domain s fuel (start+135) t a) :
    if input.size < width input then Reject text domain s start u a input base
    else ∃ k r, Counted u r input base n ∧ Link.AtPC text domain s k (start+139) r a := by
  have := h.top
  have byte : Zstd.byteAt input 0 < 256 := UInt8.toNat_lt _
  let b := countStart rv t
  have keep : Base u b base n := regs.toBase.keep (by
    intro i free; simp at free; simp only [b,countStart,put,free,↓reduceIte])
  have data : b 11 = base+1 := by
    rw [show b 11 = rv.plus (t 9) 1 from (startValues rv t).1,regs.head]
    exact Nat.mod_eq_of_lt (by omega)
  have branch := code.branch rv t
  dsimp only at branch
  simp only [(startValues rv t).2,regs.byte,highBit _ byte] at branch
  by_cases short : Zstd.byteAt input 0 < 128
  · have one : width input = 1 := by simp [width,short]
    rw [if_neg (by omega)] at branch
    have next := hit.then_tail image (by decide) branch
    have done := code.short rv b
    rw [data,show rv.plus (base+1) 0 = base+1 from Nat.mod_eq_of_lt (by omega)] at done
    rw [if_neg (by omega)]
    refine ⟨_,_,?_,next.then_tail image (by decide) done⟩
    refine ⟨keep.keep ?_,?_,?_,?_⟩
    · intro i free; simp at free; exact if_neg free.2.2.2.1
    · rw [one]; rfl
    · rw [one]; exact regs.left
    rw [number]
    rw [if_pos short]
    exact regs.byte
  rw [if_pos (by omega)] at branch
  have next := hit.then_tail image (by decide) branch
  exact long code image h keep regs.byte data regs.left live short next


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
