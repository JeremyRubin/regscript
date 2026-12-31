import ZstdReturn
import ZstdPlain
import ZstdVerifier
import ZstdDecodeVerifier

/-! From the linked z16_decode entry to the compressed_block call. The
  precondition on the encoded prefix is the native parser's result over
  body bytes. All intermediate RAM and control flow follow from execution. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w v : Registers} {start decoder reader block fuel : Nat} {body : List Byte}

theorem DecodeCode.testPrefix (code : DecodeCode (loadLinked text 0) decoder reader)
    (leaf : Link.Leaf text reader readPrefixBytes)
    (h : DirectEntry domain v) (source : Source domain v m body)
    (args : Arguments v w start) (hit : Link.AtPC text domain s fuel decoder w (direct v m)) :
    let a := parsed v w m body
    let result := prefixResult (v 11) body
    ReturnFrame v w m a ∧ ∃ t, LocalRegs v w t ∧ t 10 = result ∧
      Link.AtPC text domain s (fuel+111) (if result ≠ v 14 then decoder+126 else decoder+30) t a := by
  have := h.top
  have := h.fits 2
  have := h.innerTop
  have := h.small
  obtain ⟨keep, t, regs, result, reached⟩ := code.parse leaf h source args hit
  let a := parsed v w m body
  have frame : ReturnFrame v w m a := by
    refine ⟨args.fits h hit, ?_⟩
    intro i liveByte
    unfold live at liveByte
    exact keep i (by omega) (by omega)
  have signed : rv.signed 32 (v 14) = v 14 := by
    change sx 32 (v 14) = _
    rw [sx, if_pos (by omega)]
  refine ⟨frame, put t 11 (v 14), regs.keep (Preserved.put_reg _ 11 _ rfl), result, ?_⟩
  apply reached.then_segment leaf.toImage (k := 2) (by decide)
  rw [code.compare, regs.out,
    show rv.plus (stack v+8) 12 = stack v+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) (frame.size h) ?_
  dsimp only
  rw [signed, result]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem DecodeCode.toBlock (code : DecodeCode (loadLinked text 0) decoder reader)
    (leaf : Link.Leaf text reader readPrefixBytes)
    (resident : ResidentCode (loadLinked text 0) decoder block)
    (h : DirectEntry domain v) (source : Source domain v m body)
    (args : Arguments v w start) (hit : Link.AtPC text domain s fuel decoder w (direct v m))
    (valid : prefixResult (v 11) body = v 14) :
    let a := parsed v w m body
    ReturnFrame v w m (frameRAM v a) ∧ ∃ u, BlockCall v w u a decoder ∧
      Link.AtPC text domain s (fuel+130) block u (frameRAM v a) := by
  have := h.innerTop
  obtain ⟨frame, t, regs, result, reached⟩ := code.testPrefix leaf h source args hit
  rw [if_neg (by simp [valid])] at reached
  refine ⟨frame.keep ?_, resident.invoke leaf.toImage h regs reached (result.trans valid)
    (noTape _ _ _ valid h.size h.small)⟩
  intro i liveByte
  unfold live at liveByte
  exact frameRAM.keep (by omega)

theorem zstdToBlock (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (h : DirectEntry domain v) (source : Source domain v m body)
    (valid : prefixResult (v 11) body = v 14) :
    Link.ThroughFills Verifier.text domain (fun back =>
      ∃ w u, Arguments v w ZstdPC.raw ∧ ReturnFrame v w m (frameRAM v (parsed v w m body)) ∧
        BlockCall v w u (parsed v w m body) ZstdPC.decode ∧
        Link.AtPC Verifier.text domain back 138 ZstdPC.block u (frameRAM v (parsed v w m body))) s := by
  apply zstd_entry.invoke verifier_image entry ram h.toEntry h.small
  intro back w args hit
  obtain ⟨frame, u, block, run⟩ := zstd_decode.toBlock zstd_prefix zstd_resident h source args hit valid
  exact .done ⟨w, u, args, frame, block, run⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
