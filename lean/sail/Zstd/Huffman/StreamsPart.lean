import Zstd.Huffman.StreamsPartCode
import Zstd.Huffman.StreamsMarker
import Zstd.Huffman.StreamsBits

/-! Every jump starts a cursor in the same way. Record the surviving
    registers used to locate the next part and check its length. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

variable {p : Part} {off n : Nat}

def Part.live (p : Part) (op : Alu) (t r : Registers) : Prop :=
  match p with
  | .first => r 12 = t 12 ∧ r 17 = p.ptr op t ∧ r 15 = t 15 ∧ r 5 = op.minus (t 23) (t 15)
  | .second => r 12 = t 12 ∧ r 17 = p.ptr op t ∧ r 16 = t 16 ∧ r 15 = op.minus (t 5) (t 16)
  | .third => r 16 = p.ptr op t ∧ r 12 = t 12 ∧ r 15 = t 15
  | .last => True

structure Measured (p : Part) (t r : Registers) (left : Nat) : Prop where
  keep : Keep t r
  segment : r 11 = t 11
  next : p.live rv t r
  bits : rv.plus (r p.src) (r p.scaled) = left
  small : left < 2^31

private theorem loadedRegs (p : Part) (op : Alu) (v : Registers) (x : Nat) :
    let a := p.loaded op v x
    let b := p.marked op a
    Keep v a ∧ a p.base = p.ptr op v ∧
      b p.cmp = op.plus 0 1 ∧ b p.src = x ∧ b p.scaled = op.left (p.before op v) 3 := by
  cases p <;> refine ⟨?_,rfl,rfl,rfl,rfl⟩ <;> intro j free <;> simp at free <;>
    simp only [Part.loaded,put,free,↓reduceIte]

private theorem liveRegs (p : Part) (op : Alu) (t r : Registers) (x : Nat)
    (keep : ∀ i, i ∉ [p.src,p.mask,p.tmp] → r i = p.marked op (p.loaded op t x) i) :
    Keep t r ∧ r 11 = t 11 ∧ p.live op t r := by
  cases p <;> simp only [Part.live,Part.src,Part.mask,Part.tmp] at * <;>
    refine ⟨?_,(keep 11 (by decide)).trans rfl,?_⟩
  all_goals first
    | intro i free
      simp at free
      rw [keep i (by simp [free])]
      simp only [Part.marked,Part.loaded,Part.cmp,Part.scaled,put,free,↓reduceIte]
    | repeat' first | trivial | constructor | exact (keep _ (by decide)).trans rfl

private theorem PartCode.readByte (code : PartCode (loadLinked text 0) start p)
    (image : Link.Image text) (h : Input domain v m input)
    (same : Stable v m a) (hit : Link.AtPC text domain s fuel (start+p.pc) t a)
    (pos : p.ptr rv t = v 12+off) (pred : p.before rv t = n-1)
    (live : 0 < n) (room : off+n ≤ input.size) :
    let x := Zstd.byteAt input (off+(n-1))
    Link.AtPC text domain s (fuel+p.readSteps)
      (if x = 0 then start+502 else start+p.mark) (p.loaded rv t x) a := by
  intro x
  have := h.top
  obtain ⟨mapped,read⟩ := h.read same (off+(n-1)) (by omega)
  have addr : rv.plus (rv.plus (p.ptr rv t) (p.before rv t)) 0 = v 12+(off+(n-1)) := by
    rw [pos,pred]
    change add (add _ _) 0 = _
    unfold add
    omega
  apply hit.then_segment image (by cases p <;> decide)
  rw [code.read,addr]
  refine Link.Reaches.load mapped read ?_
  dsimp only
  by_cases zero : x = 0
  · rw [if_pos zero,if_pos zero]; exact Link.Reaches.tail _ _ _ _
  rw [if_neg zero,if_neg zero]; exact Link.Reaches.tail _ _ _ _

def stored (v : Registers) (a : RAM) (p : Part) (off : Nat) :=
  storeLE a 8 (v 2+p.slot) (v 12+off)

theorem Stable.stored (same : Stable v m a) : Stable v m (stored v a p off) := by
  have lo : 112 ≤ p.slot := by cases p <;> decide
  have hi : p.slot ≤ 160 := by cases p <;> decide
  exact same.store (by omega) (by omega)

theorem PartCode.measure (code : PartCode (loadLinked text 0) start p)
    (image : Link.Image text) (h : Input domain v m input)
    (keep : Keep v t) (same : Stable v m a) (hit : Link.AtPC text domain s fuel (start+p.pc) t a)
    (pos : p.ptr rv t = v 12+off) (pred : p.before rv t = n-1)
    (live : 0 < n) (room : off+n ≤ input.size) :
    if Zstd.byteAt input (off+(n-1)) = 0 then Reject text domain s start v m
    else ∃ k r, Measured p t r (budget input off n) ∧
      Link.AtPC text domain s k (start+p.pop+28) r (stored v a p off) := by
  let x := Zstd.byteAt input (off+(n-1))
  have path := code.readByte image h same hit pos pred live room
  dsimp only at path
  obtain ⟨unchanged,ptr,one,src,scale⟩ := loadedRegs p rv t x
  by_cases zero : Zstd.byteAt input (off+(n-1)) = 0
  · rw [if_pos zero] at path
    rw [if_pos zero]
    exact ⟨_,_,_,keep.trans unchanged,same,.inl path⟩
  rw [if_neg zero] at path
  rw [if_neg zero]
  let w := p.marked rv (p.loaded rv t x)
  have ready : Link.AtPC text domain s (fuel+p.readSteps+p.markSteps)
      (start+p.test) w (stored v a p off) := by
    apply path.then_segment image (by cases p <;> decide)
    rw [code.mark,show Zstd.byteAt input (off+(n-1)) = x from rfl,
      unchanged.stack,keep.stack,h.addr p.slot (by cases p <;> decide),ptr,pos]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have byte : x < 256 := UInt8.toNat_lt _
  have positive := Nat.pos_of_ne_zero zero
  obtain ⟨k,r,value,free,done⟩ := code.marker.run image ready
    (by cases p <;> decide) (by cases p <;> decide) one
    (by rw [show w p.src = x from src]; exact positive)
    (by rw [show w p.src = x from src]; exact byte)
  obtain ⟨kept,seg,next⟩ := liveRegs p rv t r x free
  have scaled : r p.scaled = rv.left (n-1) 3 := by
    rw [free _ (by cases p <;> decide),show w p.scaled = _ from scale,pred]
  have size := h.size
  have lo : x.log2 < 8 := (Nat.log2_lt (Nat.ne_of_gt positive)).mpr (show x < 2^8 from byte)
  rw [show w p.src = x from src] at value
  refine ⟨k,r,⟨kept,seg,next,?_,?_⟩,done⟩
  · rw [value,scaled]
    exact (bits (n := n-1) (by omega) positive byte).1
  change 8*(n-1)+x.log2 < _
  omega


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
