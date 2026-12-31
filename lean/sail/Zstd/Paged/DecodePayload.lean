import Zstd.Paged.DecodeHeader

/-! The payload of an RLE block is one byte regardless of its decoded
    length. The other two block kinds consume the advertised size. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Selected (w t : Registers) (data count x : Nat) : Prop extends Core w t where
  src : t 19 = data
  blocks : t 22 = count
  sizeReg : t 18 = size x
  kindReg : t 25 = kind x
  last : t 26%2 = x%2
  bytes : t 27 = payload x

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {data len count x : Nat}

private theorem choose (decoded : Decoded w t data len count x)
    (small : size x ≤ 16384) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+81) t z) :
    ∃ k u, Selected w u data count x ∧ u 12 = len ∧
      Link.AtPC text domain s k (ZstdPC.decode+86) u z := by
  have code : HeaderCode (loadLinked text 0) ZstdPC.decode := zstd_paged_header
  let b := payloadRegs rv t
  have core : Core w b := by
    unfold b payloadRegs
    repeat first | exact decoded.toCore | refine Core.update ?_ (by decide)
  have kindEq : b 25 = kind x := decoded.kindReg
  have sizeEq : b 18 = size x := by
    change (t 11 >>> 3) = _
    rw [decoded.header,Nat.shiftRight_eq_div_pow]
    rfl
  have select : Link.AtPC text domain s (fuel+4)
      (if kind x ≠ 1 then ZstdPC.decode+86 else ZstdPC.decode+85) b z := by
    apply hit.then_segment verifier_image (k := 4) (by decide)
    rw [code.payload]
    change Link.Reaches domain (if b 25 ≠ b 10 then _ else _) _ _
    rw [kindEq, show b 10 = 1 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  split at select
  · rename_i plain
    have lenEq : b 27 = payload x := by
      rw [payload,if_neg plain]
      change rv.plus (b 18) 0 = _
      rw [sizeEq]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨_,b,⟨core,decoded.src,decoded.blocks,sizeEq,kindEq,decoded.last,lenEq⟩,
      decoded.rest,select⟩
  rename_i run
  let r := put b 27 (rv.plus 0 1)
  have dataEq : r 27 = payload x := by rw [payload,if_pos (by omega)]; rfl
  exact ⟨_,r,⟨core.update (by decide),decoded.src,decoded.blocks,sizeEq,kindEq,decoded.last,dataEq⟩,
    decoded.rest,select.then_tail verifier_image (by decide) (code.rle _ _)⟩

private theorem minusThree {delta : Nat} (lo : 3 ≤ len) (hi : len < 2^64)
    (eq : delta = 2^64-3) : rv.plus len delta = len-3 := by
  change (len+delta)%2^64 = _
  omega

theorem payloadSize (ctx : Context domain mode v w) (frame : Frame v w a z)
    (loop : Loop w t data len count) (span : Span domain data len)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t z) :
    let raw := readLE z 3 data
    (¬Valid raw len count ∧ Back domain mode v w a 0 s) ∨
    Valid raw len count ∧ ∃ k u, Selected w u data count raw ∧ u 9 = len-3 ∧
      Link.AtPC text domain s k (ZstdPC.decode+88) u z := by
  intro raw
  rcases readHeader ctx frame loop span hit with reject |
      ⟨budget,room,supported,positive,small,b,decoded,read⟩
  · exact .inl reject
  obtain ⟨k,r,header,rest,next⟩ := choose decoded small read
  have code : HeaderCode (loadLinked text 0) ZstdPC.decode := zstd_paged_header
  let u := put r 9 (len-3)
  have test : Link.AtPC text domain s (k+2)
      (if len-3 < payload raw then ZstdPC.decode+126 else ZstdPC.decode+88) u z := by
    apply next.then_segment verifier_image (k := 2) (by decide)
    rw [code.fits,rest,minusThree room (by have := span.fits; omega) rfl]
    change Link.Reaches domain (if u 9 < u 27 then _ else _) _ _
    rw [show u 9 = len-3 from rfl,show u 27 = payload raw from header.bytes]
    split <;> exact Link.Reaches.tail _ _ _ _
  have core : Core w u := header.toCore.update (by decide)
  split at test
  · rename_i short
    exact .inl ⟨fun valid => Nat.not_lt_of_ge valid.bytes short,frame.reject ctx core.toFixed test⟩
  exact .inr ⟨⟨budget,room,supported,positive,small,by omega⟩,_,u,
    ⟨core,header.src,header.blocks,header.sizeReg,header.kindReg,header.last,header.bytes⟩,rfl,test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
