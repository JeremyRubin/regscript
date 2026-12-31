import Zstd.Paged.DecodePayload

/-! The block's output budget is bounded independently of its encoded
    length. The compressed and literal arms receive the same limit. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {data len count x pos : Nat}

private theorem limitValue (op : Alu) (t : Registers) (p n : Nat) :
    limitRegs op t p n 20 = op.subWord (op.signed 32 n) (op.signed 32 p) := rfl

private theorem limitCore (op : Alu) (sel : Core w t) (p n : Nat) :
    Core w (limitRegs op t p n) := by
  unfold limitRegs
  repeat first | exact sel | refine Core.update ?_ (by decide)

private theorem startCore (op : Alu) (sel : Core w t) : Core w (startRegs op t) := by
  unfold startRegs
  repeat first | exact sel | refine Core.update ?_ (by decide)

private theorem budget (ctx : Context domain mode v w) (output : Position w z (v 14) pos)
    (sel : Selected w t data count x) (rest : t 9 = len-3)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+88) t z) :
    ∃ k u, Selected w u data count x ∧ u 9 = len-3 ∧ u 20 = limit (v 14) pos ∧
      Link.AtPC text domain s k (ZstdPC.decode+94) u z := by
  have code : HeaderCode (loadLinked text 0) ZstdPC.decode := zstd_paged_header
  have := ctx.bounds
  let r := limitRegs rv t pos (v 14)
  have core : Core w r := limitCore rv sel.toCore pos (v 14)
  have diff : r 20 = v 14-pos := (limitValue rv t pos (v 14)).trans (wordDiff ctx.cap.2 output.fits)
  have loaded : Link.AtPC text domain s (fuel+5)
      (if v 14-pos < 16384 then ZstdPC.decode+94 else ZstdPC.decode+93) r z := by
    apply hit.then_segment verifier_image (k := 5) (by decide)
    rw [code.limit,sel.out,
      show rv.plus (w 13) 8 = w 13+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (w 13) 12 = w 13+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => ctx.output i (by omega) (by omega)) output.position ?_
    refine Link.Reaches.load (fun i lo hi => ctx.output i (by omega) (by omega)) output.size ?_
    change Link.Reaches domain (if r 20 < r 10 then _ else _) _ _
    rw [diff,show r 10 = 16384 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  unfold limit
  split at loaded
  · rw [Nat.min_eq_left (by omega)]
    exact ⟨_,r,⟨core,sel.src,sel.blocks,sel.sizeReg,sel.kindReg,sel.last,sel.bytes⟩,rest,diff,loaded⟩
  rw [Nat.min_eq_right (by omega)]
  exact ⟨_,put r 20 16384,⟨core.update (by decide),sel.src,sel.blocks,sel.sizeReg,
    sel.kindReg,sel.last,sel.bytes⟩,rest,rfl,loaded.then_tail verifier_image (by decide) (code.clamp _ _)⟩

def target (x : Nat) := if kind x = 2 then ZstdPC.decode+51 else ZstdPC.decode+97

theorem dispatch (ctx : Context domain mode v w) (frame : Frame v w a z)
    (output : Position w z (v 14) pos) (loop : Loop w t data len count)
    (span : Span domain data len) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t z) :
    let raw := readLE z 3 data
    (¬Valid raw len count ∧ Back domain mode v w a 0 s) ∨
    Valid raw len count ∧ ∃ k u, Chunk w u data len count raw (limit (v 14) pos) ∧
      Link.AtPC text domain s k (target raw) u z := by
  intro raw
  rcases payloadSize ctx frame loop span hit with bad | ⟨valid,_,u,selected,rest,next⟩
  · exact .inl bad
  obtain ⟨k,r,sel,length,maxBytes,ready⟩ := budget ctx output selected rest next
  have code : HeaderCode (loadLinked text 0) ZstdPC.decode := zstd_paged_header
  let b := startRegs rv r
  have core : Core w b := startCore rv sel.toCore
  have src : b 19 = data+3 := by
    have := span.fits
    have := valid.2.1
    change rv.plus (r 19) 3 = _
    rw [sel.src]
    exact Nat.mod_eq_of_lt (by omega)
  have kindReg : b 25 = kind raw := sel.kindReg
  refine .inr ⟨valid,k+3,b,⟨core,src,length,sel.blocks,sel.sizeReg,kindReg,sel.last,
    sel.bytes,maxBytes⟩,?_⟩
  apply ready.then_segment verifier_image (k := 3) (by decide)
  rw [code.dispatch]
  change Link.Reaches domain (if b 25 = b 10 then _ else _) _ _
  rw [kindReg,show b 10 = 2 from rfl,target]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
