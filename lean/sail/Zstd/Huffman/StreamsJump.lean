import Zstd.Huffman.StreamsJumpCode
import Zstd.Huffman.StreamsBits

/-! Finish the previous cursor before validating the next jump. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

variable {second : Bool} {left : Nat}

structure Jumped (second : Bool) (t r : Registers) (n : Nat) : Prop where
  keep : Keep t r
  segment : r 11 = t 11
  ptr : r 17 = t 17
  remaining : r (roomReg second) = t (roomReg second)
  length : r (jumpReg second) = n
  advance : if second then r 16 = t 16 else r 12 = t 12 ∧ r 15 = t 15

private theorem jumpValues (op : Alu) (t : Registers) (second : Bool) (hi lo : Nat) :
    let r := readJump op t second hi lo
    Jumped second t r (op.join (op.left hi 8) lo) ∧
      r (bitReg second) = op.plus (t 6) (t (if second then 5 else 16)) := by
  cases second
  · refine ⟨⟨?_,rfl,rfl,rfl,rfl,?_⟩,rfl⟩
    · intro i free
      simp at free
      simp only [readJump,jumpReg,bitReg,put,free,↓reduceIte,Bool.false_eq_true]
    simp only [Bool.false_eq_true,↓reduceIte]
    exact ⟨rfl,rfl⟩
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,?_⟩,rfl⟩
  · intro i free
    simp at free
    simp only [readJump,jumpReg,bitReg,put,free,↓reduceIte]
  rw [if_pos rfl]
  rfl

private theorem JumpCode.readStep (code : JumpCode (loadLinked text 0) start second)
    (image : Link.Image text) (h : Input domain v m input)
    (keep : Keep v t) (same : Stable v m a)
    (hit : Link.AtPC text domain s fuel (start+jumpPC second) t a)
    (room : 6 ≤ input.size) (src : t 12 = v 12)
    (sum : rv.plus (t 6) (t (if second then 5 else 16)) = left) (small : left < 2^31) :
    let n := Zstd.little input (jumpPos second) 2
    ∃ r, Jumped second t r n ∧
      Link.AtPC text domain s (fuel+7)
        (if t (roomReg second) < n then start+502 else start+jumpPC second+7)
        r (storeLE a 4 (v 2+(jumpSlot second+8)) left) := by
  intro n
  have := h.top
  have pos : jumpPos second ≤ 4 := by cases second <;> decide
  obtain ⟨lo,low⟩ := h.read same (jumpPos second) (by omega)
  obtain ⟨hi,high⟩ := h.read same (jumpPos second+1) (by omega)
  obtain ⟨ready,bits⟩ := jumpValues rv t second (Zstd.byteAt input (jumpPos second+1))
    (Zstd.byteAt input (jumpPos second))
  rw [joined] at ready
  have masked := congrArg rv.low (bits.trans sum)
  rw [show rv.low left = left from Nat.mod_eq_of_lt (by omega)] at masked
  refine ⟨_,ready,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.read,keep.stack,h.addr _ (by cases second <;> decide),src,
    show rv.plus (v 12) (jumpPos second+1) = v 12+(jumpPos second+1) from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) (jumpPos second) = v 12+jumpPos second from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load hi high (Link.Reaches.load lo low (Link.Reaches.store masked ?_))
  rw [ready.length,show Zstd.little input (jumpPos second) 2 = n from rfl]
  by_cases over : t (roomReg second) < n
  · rw [if_pos over,if_pos over]; exact Link.Reaches.tail _ _ _ _
  rw [if_neg over,if_neg over]; exact Link.Reaches.tail _ _ _ _

theorem JumpCode.run (code : JumpCode (loadLinked text 0) start second)
    (image : Link.Image text) (h : Input domain v m input)
    (keep : Keep v t) (same : Stable v m a)
    (hit : Link.AtPC text domain s fuel (start+jumpPC second) t a)
    (room : 6 ≤ input.size) (src : t 12 = v 12)
    (sum : rv.plus (t 6) (t (if second then 5 else 16)) = left) (small : left < 2^31) :
    let n := Zstd.little input (jumpPos second) 2
    if t (roomReg second) < n ∨ n = 0 then Reject text domain s start v m
    else ∃ k r, Jumped second t r n ∧ Link.AtPC text domain s k (start+jumpPC second+8)
      r (storeLE a 4 (v 2+(jumpSlot second+8)) left) := by
  intro n
  obtain ⟨r,regs,path⟩ := code.readStep image h keep same hit room src sum small
  have stable : Stable v m (storeLE a 4 (v 2+(jumpSlot second+8)) left) := by
    cases second <;> apply same.store <;> unfold jumpSlot <;> simp <;> omega
  by_cases over : t (roomReg second) < Zstd.little input (jumpPos second) 2
  · rw [if_pos over] at path
    rw [if_pos (.inl over)]
    exact ⟨_,_,_,keep.trans regs.keep,stable,.inl path⟩
  rw [if_neg over] at path
  have check := code.check rv r
  rw [regs.length] at check
  by_cases empty : Zstd.little input (jumpPos second) 2 = 0
  · rw [if_pos empty] at check
    rw [if_pos (.inr empty)]
    exact ⟨_,_,_,keep.trans regs.keep,stable,.inl (path.then_tail image (by decide) check)⟩
  rw [if_neg empty] at check
  rw [if_neg (by unfold n; omega)]
  exact ⟨_,r,regs,path.then_tail image (by decide) check⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
