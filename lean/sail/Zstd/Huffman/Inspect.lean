import Zstd.Huffman.Frame
import ZstdBlockDirect

/-! Enter the linked block after checking the resident size field.
    A shorter body can still fail before the first payload byte. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u t r : Registers} {m a z : RAM}
  {pc fuel : Nat} {body : List Byte}


theorem zstdInspectBody {first : Byte} {tail : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (first::tail)) :
    Link.ThroughFills text domain (fun back => if (first::tail).length ≤ v 14 then
      ∃ w u a k, CodedFrame domain v m w u a (first::tail) ∧
        Link.AtPC text domain back k ZstdPC.block u (frameRAM v a)
      else DirectFailure domain v pc back) s := by
  let body := first::tail
  have prefixEq : prefixResult (v 11) (sizeField (v 14) ++ body) =
      if body.length ≤ v 14 then v 14 else 0 := by
    have := h.space
    have := h.dataAbove
    exact (sizeField.shape h.small).result h.small (by omega)
      (by simp [body])
  by_cases admitted : body.length ≤ v 14
  case neg =>
    rw [if_neg admitted] at prefixEq
    have invalid : prefixResult (v 11) (sizeField (v 14) ++ body) ≠ v 14 := by
      rw [prefixEq]; exact Ne.symm h.size
    apply (zstdMismatch entry ram link h.toDirectEntry h.source invalid).map
    rintro back ⟨_,r,_,kept,status,done⟩
    rw [if_neg admitted]
    exact ⟨_,r,_,kept,status,done⟩
  rw [if_pos admitted] at prefixEq
  apply (zstdToBlock entry ram h.toDirectEntry h.source prefixEq).map
  rintro back ⟨w,u,args,frame,call,hit⟩
  have layout := h.layout w (Nat.le_trans admitted h.small)
  obtain ⟨input,bytes⟩ := Block.LiteralInput.fromCall h layout frame call hit
  rw [if_pos admitted]
  exact ⟨w,u,_,_,⟨args,frame,call,input,layout,rfl,bytes⟩,hit⟩

theorem CodedFrame.truncated (ctx : CodedFrame domain v m w u a body)
    (hit : Link.AtPC text domain s fuel ZstdPC.block u (frameRAM v a))
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (short : u 12 < Block.headerBytes (Block.byte u (frameRAM v a))) :
    DirectFailure domain v pc s := by
  have fail := Block.zstdBlockTruncated hit ctx.input ctx.call.link short
  obtain ⟨r,z,same,status,done⟩ :=
    Block.rejectedDirect h link ctx.args ctx.frame ctx.call fail
  exact ⟨_,r,z,same,status,done⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
