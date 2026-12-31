import Zstd.Huffman.Frame

/-! The sequence loop shares the decoder call chain for raw, repeated
    and Huffman literals. It does not reparse the literal header. -/
namespace RegScript.RV64.SailProof.ZstdOp

structure LoopFrame (domain : Nat → Prop) (v : Registers) (m : RAM)
    (w u : Registers) (a : RAM) : Prop where
  args : Arguments v w ZstdPC.raw
  frame : ReturnFrame v w m (frameRAM v a)
  call : BlockCall v w u a ZstdPC.decode
  input : Block.Input domain u

variable {domain : Nat → Prop} {v w u t : Registers} {m a : RAM}

theorem DirectFirst.loopFrame (ctx : DirectFirst domain v m w u t a) :
    LoopFrame domain v m w u a :=
  ⟨ctx.args,ctx.frame,ctx.call,ctx.input⟩

theorem CodedFrame.loopFrame {body : List WordEncoding.Byte}
    (ctx : CodedFrame domain v m w u a body) : LoopFrame domain v m w u a :=
  ⟨ctx.args,ctx.frame,ctx.call,ctx.input⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
