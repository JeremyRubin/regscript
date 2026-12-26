import Zstd.Paged.DecodeWireBytes

/-! A non-compressed header builds the descriptor in the first
    96 bytes of the decode frame. Source reads select raw bytes or
    the single repeated byte according to that descriptor. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {o : Output} {start count x : Nat} {input : ByteArray} {aux : Carry}
  {seed b : RAM} {c : Zstd.Cursor} {out made : Zstd.Bytes} {block : Zstd.Decoded}
variable {data len bound : Nat}

theorem Fixed.fits (fixed : Fixed w t) (ctx : Context domain mode v w)
    (hit : Link.AtPC text domain s fuel pc t z) : ∀ i, t i < 2^64 := by
  obtain ⟨_, _, ready, _⟩ := hit
  intro i
  by_cases phys : 0 < i ∧ i < 32
  · obtain ⟨word,eq,_⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = t (i-1+1) at eq
    rw [Nat.sub_add_cancel phys.1] at eq
    rw [← eq]
    exact word.isLt
  rw [fixed.keep i (by simp [volatile]; omega) (by omega) (by simp [decodeSlots]; omega)]
  exact ctx.fits i

theorem Space.literalRegion (space : Space domain v w o start input)
    (ctx : Context domain mode v w)
    (nest : Nested w t data len count x bound) (plain : kind x ≠ 2)
    (hit : Link.AtPC text domain s fuel pc t z) : Literal.Region domain t o := by
  have := ctx.bounds
  have := ctx.top
  have := space.ptr
  have := space.tape
  have := space.buffer
  obtain ⟨out,desc,_⟩ := nest.literals plain
  have := nest.sp
  refine ⟨⟨nest.toFixed.fits ctx hit,by rw [nest.sp]; exact space.room,?_⟩,
    space.layout,out.trans space.ptr.symm,space.paged,space.visit,by omega,by omega,by omega,
    .inl (by omega),.inl (by omega),.inl (by omega)⟩
  change Mapped domain 112 (t 2-112)
  rw [nest.sp]
  exact space.stack

theorem sourceSpan (low : kind x ≤ 1) : Literal.span (kind x) (size x) = payload x := by
  unfold Literal.span payload
  split <;> split <;> omega

theorem PlainBlock.literal (lit : PlainBlock input c x block)
    (ctx : Context domain mode v w) (space : Space domain v w o start input)
    (act : Active o start input aux seed z c out)
    (ok : Accepted x (input.size-c.offset) count bound) (plain : kind x ≠ 2)
    (nest : Nested w t (start+c.offset) (input.size-c.offset) count x bound) :
    Literal.Plain domain t o (kind x) 0 out.size (t 13) (start+c.offset+3)
      (callRAM w z (start+c.offset) x) (Zstd.memory (out ++ block.literals)) := by
  obtain ⟨low,ptr,tag,n,_⟩ := ok.literalFields plain (act.span space) w z
  obtain ⟨_,desc,qty⟩ := nest.literals plain
  have := ctx.top
  have := ctx.bounds
  have := space.ptr
  have := space.buffer
  have := space.above
  have := space.apart
  have := space.inputSpan.fits
  have := ok.1.endPtr
  have := ok.1.size
  have source : Literal.span (kind x) (size x+0) = payload x := sourceSpan low
  rw [qty]
  refine ⟨?_,desc.symm ▸ ptr,?_,?_,low,by omega,by omega,by omega,?_,by omega,by omega,by omega,?_⟩
  · rw [desc]
    exact ⟨by omega,fun i lo hi => ctx.stack i lo (by omega)⟩
  · rw [desc]
    exact tag
  · rw [desc]
    exact n
  · exact fun i lo hi => space.inputSpan.mapped i (by omega) (by omega)
  intro i hi
  have bound : Literal.sourceStep (kind x) i < payload x := by
    rw [← source]
    unfold Literal.sourceStep Literal.span
    split <;> omega
  apply UInt8.toNat_inj.mp
  rw [callRAM.keep _ _ _ _ _ (.inr (by omega)),
    show start+c.offset+3 + Literal.sourceStep (kind x) i =
      start+(c.offset+3 + Literal.sourceStep (kind x) i) by omega,
    act.bytes _ (by omega),Zstd.memory,Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,lit.bytes i hi]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
