import Zstd.Huffman.InlineDispatchVerifier
import Zstd.Huffman.InlineState

/-! The saved destination is outside every cursor and the output.
    It is read at entry and reloaded at the end of each visit. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

theorem entry {dst : Nat}
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+1244) u m)
    (desc : Descriptor domain (u 2+96)) (slot : Mapped domain 8 (u 2+24))
    (dest : readLE m 8 (u 2+24) = dst) (avail : readLE m 4 (u 2+96+88) = available)
    (small : available < 2^31) (len : u 22 < 2^31) :
    ∃ v, Block.IterHeld u v ∧ v 10 = u 22 ∧ v 11 = dst ∧ v 15 = available ∧
      Link.AtPC Verifier.text domain s (fuel+4) (ZstdPC.block+1253) v m := by
  have := desc.fits
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.block := zstd_inline_dispatch
  let v := put (put (put u 15 available) 11 dst) 10 (u 22)
  refine ⟨v,?_,rfl,rfl,rfl,?_⟩
  · intro i free
    simp at free
    simp only [v,put,free,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  rw [code.entry,show rv.plus (u 2) 184 = u 2+184 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 2) 24 = u 2+24 from Nat.mod_eq_of_lt (by omega),
    show u 2+184 = u 2+96+88 by omega]
  refine Link.Reaches.load (desc.slot 88 (by decide)) avail (Link.Reaches.load slot dest ?_)
  rw [show rv.signed 32 available = available from if_pos small,
    show rv.plus (u 22) 0 = u 22 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
