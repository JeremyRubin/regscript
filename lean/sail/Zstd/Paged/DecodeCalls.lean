import Zstd.Paged.DecodeNested
import Zstd.Paged.Visits

/-! A raw or RLE block initializes its literal record even on the
    oversize rejection path. The callback and data transfers happen
    inside emit_literals, after the limit check. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {data len count x bound pos : Nat}

private def clearRegs (op : Alu) (t : Registers) :=
  put (put (put t 12 (op.plus 0 80)) 10 (op.plus (t 2) 16)) 11 (op.plus 0 0)

private theorem clearKeep (op : Alu) (t : Registers) (link : Nat) :
    Restores t (put (clearRegs op t) 1 link) := by
  intro i ne q
  have other : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at q; omega
  simp only [clearRegs,put,ne,other,↓reduceIte]

private theorem literalKeep (op : Alu) (t : Registers) (link : Nat) :
    Restores t (put (literalRegs op t) 1 link) := by
  intro i ne q
  have other : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 := by simp [volatile] at q; omega
  simp only [literalRegs,put,ne,other,↓reduceIte]

theorem literals (ctx : Context domain mode v w) (frame : Frame v w a z)
    (valid : Valid x len count) (tag : kind x ≠ 2) (chunk : Chunk w t data len count x bound)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+97) t z) :
    Link.ThroughFills text domain (Preparing domain mode v w a z data len count x bound) s := by
  have code : CallsCode (loadLinked text 0) ZstdPC.decode := zstd_paged_calls
  have := ctx.top
  have := ctx.bounds
  have := valid.size
  have small : kind x < 4 := Nat.mod_lt _ (by decide)
  let args := put (clearRegs rv t) 1 (address (ZstdPC.decode+102))
  have request := hit.then_tail verifier_image (by decide) (code.scratch _ _)
  have clear : Link.AtPC text domain s (fuel+5) 49153 args z :=
    request.then_tail verifier_image (by decide) (Replay.direct_call code.clear _)
  have dest : args 10 = base w+16 := by
    change rv.plus (t 2) 16 = _
    rw [chunk.sp,ctx.add 16 (by decide)]
  have zero : args 11 = 0 := rfl
  have length : args 12 = 80 := rfl
  have safe : Link.FillCall domain args (ZstdPC.decode+102) := by
    refine ⟨rfl,?_,?_⟩
    · rw [dest,length]; omega
    rw [dest,length]
    exact fun i lo hi => ctx.stack i (by omega) (by omega)
  apply Link.ThroughFills.call clear safe
  intro back r ready mem same
  rw [dest,zero,length] at mem
  have kept : Chunk w r data len count x bound := (chunk.call (clearKeep rv t _)).call same
  have stored : Link.AtPC text domain back 4
      (if bound < size x then ZstdPC.decode+126 else ZstdPC.decode+106) r (callRAM w z data x) := by
    rw [callRAM,if_neg tag]
    apply verifier_image.segment (v := r) (after := literalRAM w z data x)
      (dest := address (if bound < size x then ZstdPC.decode+126 else ZstdPC.decode+106)) (by decide) ready mem
    rw [code.plain,kept.sp,kept.src,kept.kindReg,kept.sizeReg,kept.maxBytes,
      ctx.add 0 (by decide),ctx.add 8 (by decide),ctx.add 12 (by decide),
      show rv.low (kind x) = kind x from Nat.mod_eq_of_lt (by omega),
      show rv.low (size x) = size x from Nat.mod_eq_of_lt (by omega)]
    apply Link.Reaches.store rfl
    apply Link.Reaches.store rfl
    apply Link.Reaches.store rfl
    split <;> exact Link.Reaches.tail _ _ _ _
  apply Link.ThroughFills.done
  split at stored
  · rename_i tooBig
    exact .inl ⟨fun ok => Nat.not_lt_of_ge (ok.2 tag) tooBig,
      (frame.nested ctx).reject ctx kept.toFixed stored⟩
  have setup := stored.then_tail verifier_image (by decide) (code.emit _ _)
  have called := setup.then_tail verifier_image (by decide) (Replay.direct_call code.literals _)
  let b := put (literalRegs rv r) 1 (address (ZstdPC.decode+112))
  have regs : Chunk w b data len count x bound := kept.call (literalKeep rv r _)
  unfold Preparing
  rw [blockPC,if_neg tag]
  refine .inr ⟨⟨valid,fun _ => by omega⟩,_,b,⟨regs,?_,?_,fun eq => (tag eq).elim,?_⟩,called⟩
  · rw [resumePC,if_neg tag]; rfl
  · change rv.plus (r 2) 96 = _
    rw [kept.sp,ctx.add 96 (by decide)]
  intro _
  change rv.plus (r 8) 0 = _ ∧ rv.plus (r 2) 0 = _ ∧ rv.plus (r 18) 0 = _
  rw [kept.out,kept.sp,kept.sizeReg,ctx.add 0 (by decide)]
  exact ⟨Nat.mod_eq_of_lt (by omega),rfl,Nat.mod_eq_of_lt (by omega)⟩

theorem prepare (ctx : Context domain mode v w) (frame : Frame v w a z)
    (output : Position w z (v 14) pos) (loop : Loop w t data len count)
    (span : Span domain data len) (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t z) :
    Link.ThroughFills text domain
      (Preparing domain mode v w a z data len count (readLE z 3 data) (limit (v 14) pos)) s := by
  rcases dispatch ctx frame output loop span hit with ⟨bad,back⟩ | ⟨valid,_,r,chunk,next⟩
  · exact .done (.inl ⟨fun ok => bad ok.1,back⟩)
  unfold target at next
  split at next
  · rename_i tag
    exact .done (compressed ctx span valid (Nat.min_le_right ..) tag chunk next)
  rename_i tag
  exact literals ctx frame valid tag chunk next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
