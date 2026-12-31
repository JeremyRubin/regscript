import Zstd.Huffman.FseReadState
import Zstd.Huffman.FseReadVerifier

/-! Join both read_fse outcomes at the linked caller. A successful
    table alone is insufficient. The remaining weight stream must
    include a nonzero final byte marking the end of the bits. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {s : Cpu} {w t r v : Registers} {a b : RAM} {fuel : Nat}
  {table : Zstd.Table} {rest : ByteArray} {decoded : Option (Zstd.Table × ByteArray)}

private theorem markerFields (op : Alu) (v : Registers) (p byte : Nat) :
    let u := weightMarkerRegs op v p byte
    Preserved v u ∧ u 10 = p ∧ u 11 = byte ∧ u 13 = op.plus (v 13) (2^64-1) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i quiet
  have other : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 13 := by simp [volatile] at quiet; omega
  simp only [weightMarkerRegs,put,other,↓reduceIte]

private theorem WeightReadCode.stream {text : List Nat}
    (code : WeightReadCode (loadLinked text 0) ZstdPC.block) (image : Link.Image text)
    (h : Input domain w) (start : w 11 ≤ t 22) (stop : t 22+t 21 ≤ w 11+w 12)
    (info : WeightTable w t a b table rest) (ready : WeightKept w t a v b)
    (status : v 10 = 1) (hit : Link.AtPC text domain s fuel (ZstdPC.block+98) v b) :
    ∃ k u, WeightKept w t a u b ∧
      if rest.size = 0 ∨ Zstd.byteAt rest (rest.size-1) = 0 then
        Link.AtPC text domain s k (ZstdPC.block+502) u b
      else WeightStream t u rest ∧ Link.AtPC text domain s k (ZstdPC.block+106) u b := by
  have := h.top
  have := h.fits 2
  have := h.range
  have := info.short
  have check := code.status rv v
  rw [if_neg (by omega)] at check
  have accepted := hit.then_tail image (by decide) check
  let x := put v 13 rest.size
  have left : Link.AtPC text domain s (fuel+3)
      (if rest.size = 0 then ZstdPC.block+502 else ZstdPC.block+101) x b := by
    apply accepted.then_segment image (k := 2) (by decide)
    rw [code.length,ready.stack,show rv.plus (sp w) 736 = sp w+736 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) info.length ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have keep : WeightKept w t a x b := ready.keep (Preserved.put_reg v 13 _ rfl)
  by_cases empty : rest.size = 0
  · rw [if_pos empty] at left
    exact ⟨fuel+3,x,keep,by rw [if_pos (.inl empty)]; exact left⟩
  rw [if_neg empty] at left
  let p := t 22+t 21-rest.size
  let byte := Zstd.byteAt rest (rest.size-1)
  have byteEq : readLE b 1 (p+(rest.size-1)) = byte := by
    rw [readLE]
    exact info.bytes _ (by omega)
  have small : byte < 256 := by rw [← byteEq]; exact read_fits _ 1 _
  have dec : rv.plus (x 13) (2^64-1) = rest.size-1 := by
    rw [show x 13 = rest.size from rfl]
    change (rest.size+(2^64-1))%2^64 = _
    omega
  have last : rv.plus (rv.plus p (rest.size-1)) 0 = p+(rest.size-1) := by
    change ((p+(rest.size-1))%2^64+0)%2^64 = _
    unfold p
    omega
  let u := weightMarkerRegs rv x p byte
  have done : Link.AtPC text domain s (fuel+8)
      (if byte = 0 then ZstdPC.block+502 else ZstdPC.block+106) u b := by
    apply left.then_segment image (k := 5) (by decide)
    rw [code.marker,keep.stack,show rv.plus (sp w) 728 = sp w+728 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) info.cursor ?_
    rw [dec,last]
    have mapped : Mapped domain 1 (p+(rest.size-1)) := by
      unfold p
      exact fun i lo hi => h.source i (by omega) (by omega)
    refine Link.Reaches.load mapped byteEq ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  obtain ⟨same,data,marker,before⟩ := markerFields rv x p byte
  change u 11 = byte at marker
  refine ⟨fuel+8,u,keep.keep same,?_⟩
  by_cases zero : byte = 0
  · rw [if_pos zero] at done
    rw [if_pos (.inr zero)]
    exact done
  rw [if_neg zero] at done
  rw [if_neg (not_or.mpr ⟨empty,zero⟩)]
  exact ⟨⟨data,marker,before.trans dec,by omega,by rw [marker]; omega,
    by rw [marker]; exact small⟩,done⟩

theorem WeightFseCall.afterReader (call : WeightFseCall t r a)
    (h : Input domain w) (fixed : Fixed w t) (above : w 2 ≤ w 11)
    (start : w 11 ≤ t 22) (stop : t 22+t 21 ≤ w 11+w 12)
    (reply : Fse.ReaderReturn domain r (weightFseRAM t a) (ZstdPC.block+98) (weightInput t a) decoded s) :
    WeightReturn domain w t a decoded s := by
  have code : WeightReadCode (loadLinked text 0) ZstdPC.block := zstd_weight_read
  have stack := call.stack.trans fixed.stack
  have input := call.input
  have dst := call.table
  have out := call.log
  rw [fixed.stack] at input dst out
  unfold Fse.ReaderReturn at reply
  cases decoded with
  | none =>
    obtain ⟨n,b,⟨v,same,status,hit⟩,_,hold⟩ := reply
    rw [stack,out] at hold
    have ready : WeightKept w t a v b := call.keptAfter fixed same
      fun i lo area => hold i lo (by omega)
    have check := code.status rv v
    rw [if_pos status] at check
    exact ⟨_,v,b,ready,hit.then_tail verifier_image (by decide) check⟩
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    obtain ⟨left,tail,n,b,⟨v,same,status,hit⟩,rows,depth,small,short,next,len,_,hold⟩ := reply
    rw [stack,out,dst,input,call.max] at hold
    have ready : WeightKept w t a v b := call.keptAfter fixed same
      fun i lo area => hold i lo (by omega) (by omega) (by omega)
    have ptr : Fse.src r (weightFseRAM t a) = t 22 := call.src
    have size : Fse.size r (weightFseRAM t a) = t 21 := call.len
    rw [dst] at rows
    rw [out] at depth
    rw [call.max] at small
    rw [size] at short
    rw [input,ptr,size] at next
    rw [input] at len
    rw [weightInput.size] at tail
    have count : rest.size = left := by rw [tail,ByteArray.size_extract,weightInput.size]; omega
    rw [← count] at tail short next len
    have := h.top
    have info : WeightTable w t a b table rest :=
      ⟨rows,depth,small,short,next,len,tail,ready.bytes (by omega) short tail⟩
    obtain ⟨k,u,kept,result⟩ :=
      code.stream verifier_image h start stop info ready status hit
    exact ⟨k,u,b,kept,info,result⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
