import Zstd.Huffman.StreamsPart
import Zstd.Huffman.StreamsEnd
import Zstd.Huffman.StreamsJump
import Zstd.Huffman.StreamsPlan

/-! The third stream starts after two explicit lengths. The final
    cursor uses the third stream's end pointer and the residual size. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v t u r : Registers}
  {m a b : RAM} {input : ByteArray} {start fuel : Nat}

variable {off n : Nat}

private theorem lastIndex {size : Nat} (small : size ≤ 131072) (room : off+n < size) :
    rv.plus (size-off) (rv.xor n (2^64-1)) = size-(off+n)-1 := by
  have inv : n ^^^ (2^64-1) = 2^64-1-n := by
    have eq := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 64 n))
    simpa only [BitVec.toNat_xor,BitVec.toNat_allOnes,BitVec.toNat_not,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2^64)] using eq
  change (size-off+(n ^^^ (2^64-1)))%2^64 = _
  rw [inv]
  omega

private theorem lastRun (part : PartCode (loadLinked text 0) start .last)
    (endCode : EndCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (hit : Link.AtPC text domain s fuel (start+889) t a)
    (keep : Keep v t) (same : Stable v m a)
    (seg : t 11 = (v 8+3)/4) (base : t 16 = v 12+off)
    (len : t 12 = n) (rest : t 15 = input.size-off) (room : off+n < input.size) :
    Result text domain s start v m (lastRAM v a input (off+n)) := by
  have := h.top
  have ptr : Part.last.ptr rv t = v 12+(off+n) := by
    rw [Part.ptr,base,len,←Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have index : Part.last.before rv t = input.size-(off+n)-1 := by
    rw [Part.before,rest,len]
    exact lastIndex h.size room
  have read := part.measure image h keep same hit ptr index (by omega) (by omega)
  rw [lastRAM]
  dsimp only
  split at read
  · rename_i zero
    rw [if_pos (.inr zero)]
    exact read
  rename_i live
  rw [if_neg (by omega)]
  obtain ⟨k,r,measured,exit⟩ := read
  exact endCode.finish image h (keep.trans measured.keep)
    (same.stored (p := .last) (off := off+n)) exit
    measured.bits measured.small (measured.segment.trans seg)

theorem decrement {n : Nat} (positive : 0 < n) (small : n ≤ 131072) :
    rv.plus n (2^64-1) = n-1 := by
  change add n _ = _
  unfold add
  omega

theorem advance {v : Registers} (h : Input domain v m input)
    (room : off+n ≤ input.size) : rv.plus (v 12+off) n = v 12+(off+n) := by
  have := h.top
  rw [←Nat.add_assoc]
  exact Nat.mod_eq_of_lt (by omega)

theorem thirdRun (third : PartCode (loadLinked text 0) start .third)
    (last : PartCode (loadLinked text 0) start .last) (endCode : EndCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain v m input)
    (hit : Link.AtPC text domain s fuel (start+784) t a)
    (keep : Keep v t) (same : Stable v m a) (seg : t 11 = (v 8+3)/4)
    (ptr : Part.third.ptr rv t = v 12+off) (rest : t 15 = input.size-off)
    (len : t 12 = Zstd.little input 4 2)
    (live : 0 < Zstd.little input 4 2) (room : off+Zstd.little input 4 2 ≤ input.size) :
    Result text domain s start v m (thirdRAM v a input off) := by
  let n := Zstd.little input 4 2
  have := h.size
  have index : Part.third.before rv t = n-1 := by
    rw [Part.before,len]
    exact decrement live (by omega)
  have read := third.measure image h keep same hit ptr index live room
  rw [thirdRAM,partRAM,if_neg (by omega)]
  split at read
  · rename_i zero
    rw [if_pos zero]
    exact read
  rename_i nz
  rw [if_neg nz]
  obtain ⟨k,r,measured,exit⟩ := read
  obtain ⟨base,sz,remaining⟩ := measured.next
  have kept := keep.trans measured.keep
  have path := endCode.thirdCursor image h kept same.stored exit measured.bits measured.small
  split at path
  · rename_i empty
    have done : input.size-(off+n) = 0 := by omega
    rw [lastRAM]
    dsimp only
    rw [if_pos (.inl done)]
    exact path
  have stay : Keep v (put r 17 (budget input off n)) := by
    intro i free
    rw [put,if_neg (by simp at free; omega),kept i free]
  exact lastRun last endCode image h path stay (same.cursor (by decide) (by decide))
    (measured.segment.trans seg) (base.trans ptr) (sz.trans len) (remaining.trans rest) (by omega)


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
