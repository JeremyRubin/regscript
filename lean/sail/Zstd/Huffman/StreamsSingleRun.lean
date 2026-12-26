import Zstd.Huffman.StreamsSingleCode
import Zstd.Huffman.StreamsPrefix
import Zstd.Huffman.StreamsBits
import Zstd.Huffman.StreamsMarker

/-! In the single-stream format a nonempty payload and nonzero
    marker suffice. Even the marker-only payload starts a live cursor. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

private theorem singleRegs (op : Alu) (v : Registers) (x : Nat) :
    let t := singleRead op v x
    Keep v t ∧ t 12 = v 12 ∧ t 11 = op.plus (v 23) (2^64-1) ∧ t 15 = x := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i free
  simp at free
  simp only [singleRead,put,free,↓reduceIte]

private theorem SingleCode.load (code : SingleCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input) (live : input.size ≠ 0)
    (hit : Link.AtPC text domain s fuel (start+271) v (setup v m (v 8))) :
    let x := Zstd.byteAt input (input.size-1)
    ∃ t, Keep v t ∧ t 12 = v 12 ∧ t 11 = input.size-1 ∧ t 15 = x ∧
      Link.AtPC text domain s (fuel+4) (if x = 0 then start+502 else start+275) t
        (setup v m (v 8)) := by
  intro x
  have := h.top
  have := h.size
  have pos : rv.plus (v 23) (2^64-1) = input.size-1 := by
    rw [h.length]; change add _ _ = _; unfold add; omega
  have addr : rv.plus (rv.plus (v 12) (input.size-1)) 0 = v 12+(input.size-1) := by
    change add (add _ _) 0 = _; unfold add; omega
  obtain ⟨mapped,read⟩ := h.read (stableSetup _ _ _) (input.size-1) (by omega)
  obtain ⟨keep,data,n,byte⟩ := singleRegs rv v x
  refine ⟨_,keep,data,n.trans pos,byte,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.read]
  dsimp only
  rw [pos,addr]
  refine Link.Reaches.load mapped read ?_
  rw [show Zstd.byteAt input (input.size-1) = x from rfl]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem SingleCode.consume (code : SingleCode (loadLinked text 0) start)
    (marker : MarkerCode (loadLinked text 0) (start+278) (start+391) 15 12 12 15 16)
    (image : Link.Image text) (h : Input domain v m input)
    (hit : Link.AtPC text domain s fuel (start+275) t (setup v m (v 8)))
    (keep : Keep v t) (ptr : t 12 = v 12) (pos : t 11 = input.size-1)
    (last : t 15 = Zstd.byteAt input (input.size-1)) (nz : t 15 ≠ 0) :
    Result text domain s start v m
      (some (cursor v (setup v m (v 8)) 112 0 (budget input 0 input.size))) := by
  let a := storeLE (setup v m (v 8)) 8 (v 2+112) (v 12)
  have next : Link.AtPC text domain s (fuel+3) (start+278) (singleMark rv t) a := by
    apply hit.then_segment image (by decide)
    rw [code.mark,keep.stack,h.addr 112 (by decide),ptr]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have byte : t 15 < 256 := by rw [last]; exact UInt8.toNat_lt _
  obtain ⟨k,r,value,same,done⟩ := marker.run image next (by decide) (by decide)
    rfl (Nat.pos_of_ne_zero nz) byte
  have stable : Keep v r := by
    intro i free
    rw [same i (by simp at free; simp [free]),← keep i free]
    simp at free
    simp only [singleMark,put,free,↓reduceIte]
  have x : r 12 = (t 15).log2 := value
  have y : r 11 = rv.left (input.size-1) 3 := by rw [same 11 (by decide),← pos]; rfl
  obtain ⟨sum,bound⟩ := bits (n := input.size-1) (by have := h.size; omega)
    (Nat.pos_of_ne_zero nz) byte
  have exactBits : rv.low (rv.plus (r 12) (r 11)) = budget input 0 input.size := by
    rw [x,y,sum,show rv.low (8*(input.size-1)+(t 15).log2) = _ from Nat.mod_eq_of_lt bound,
      budget,Nat.zero_add,last]
  refine ⟨(stableSetup _ _ _).cursor (by decide) (by decide),k+3,
    put r 11 (rv.plus (r 12) (r 11)),?_,?_⟩
  · intro i free
    rw [put,if_neg (by simp at free; omega),stable i free]
  apply done.then_segment image (by decide)
  rw [code.finish]
  dsimp only
  rw [stable.stack,h.addr 120 (by decide)]
  exact Link.Reaches.store exactBits (Link.Reaches.tail _ _ _ _)

theorem SingleCode.run (code : SingleCode (loadLinked text 0) start)
    (marker : MarkerCode (loadLinked text 0) (start+278) (start+391) 15 12 12 15 16)
    (init : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (hit : Link.AtPC text domain s fuel (start+268) v (clear v m)) :
    Result text domain s start v m
      ((Zstd.startBits input).map (cursor v (setup v m (v 8)) 112 0)) := by
  have ready := init.singleSetup image h hit
  rw [startBits,markerBits,Nat.zero_add]
  by_cases empty : input.size = 0
  · rw [if_pos empty] at ready
    rw [if_pos (.inl empty)]
    exact ⟨_,v,_,fun _ _ => rfl,stableSetup _ _ _,.inl ready⟩
  rw [if_neg empty] at ready
  obtain ⟨t,keep,ptr,pos,last,path⟩ := code.load image h empty ready
  by_cases zero : Zstd.byteAt input (input.size-1) = 0
  · rw [if_pos zero] at path
    rw [if_pos (.inr zero)]
    exact ⟨_,t,_,keep,stableSetup _ _ _,.inl path⟩
  rw [if_neg zero] at path
  rw [if_neg (by omega)]
  exact code.consume marker image h path keep ptr pos last (by rw [last]; exact zero)


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
