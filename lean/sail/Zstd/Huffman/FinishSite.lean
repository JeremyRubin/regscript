import Zstd.Huffman.FinishState

/-! The shared final call receives a resident output slice. Its
    destination is disjoint from the literal descriptor, code table,
    input and the live bytes in both calling stack frames. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)
open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {s : Cpu} {v w u t r b : Registers} {m a z A : RAM}
  {body : List Byte} {tree : Zstd.Huffman} {ss : List Segment}
  {fuel pc pos n idx width : Nat} {out : Array UInt8}

theorem LoopFrame.drainSite (ctx : LoopFrame domain v m w u a)
    (h : LiteralEntry domain v m body)
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (fit : pos+n ≤ v 14) (output : LoopOutput domain v u z pos)
    (call : Block.FinalCall u t n) (hit : Link.AtPC text domain s fuel ZstdPC.emit t z) :
    Emit.CodedSite domain t z (v 10) (v 11) (v 11+v 12) (v 13) pos := by
  have := ctx.call.sp
  have := ctx.call.output
  have := ctx.call.state
  have := ctx.input.top
  have := h.top
  have := h.innerTop
  have := h.outputAbove
  have := call.stack
  have := call.output
  have := call.literals
  have := call.count
  have := call.state
  have := h.small
  have := h.dataAbove
  have := output.fits
  have := space.above
  have := space.room
  have := buffers.endPtr
  have := buffers.input
  refine ⟨⟨call.regs ctx.input.toStack hit,by omega,?_⟩,?_,by omega,by omega,by omega,
    by rw [call.output]; exact output.tape,by rw [call.output]; exact output.base,
    by rw [call.output]; exact output.position,⟨⟨by omega,?_,by omega,by omega⟩,by omega,by omega⟩,
    by omega,by omega,by omega,by omega⟩
  · unfold Emit.sp
    exact fun i lo hi => space.stack i (by omega) (by omega)
  · exact fun i lo hi => output.mapped i (by omega) (by omega)
  exact fun i lo hi => h.buffer i (by omega) (by omega)

theorem LoopFrame.codedSaved (ctx : LoopFrame domain v m w u a)
    (h : LiteralEntry domain v m body) (saved : ReturnBytes v u (frameRAM v a) z)
    (call : Block.FinalCall u t n) (stable : Emit.CodedStable t z A (v 13) pos) :
    ReturnBytes v u (frameRAM v a) A := by
  have := ctx.call.sp
  have := ctx.call.output
  have := ctx.call.state
  have := ctx.input.top
  have := h.top
  have := h.innerTop
  have := h.outputAbove
  have := call.stack
  have := call.output
  have := call.literals
  have := call.count
  constructor
  · intro i lo hi
    exact (stable.outside i (by omega) (by omega) (by omega) (by omega)).trans
      (saved.spills i lo hi)
  intro i needed
  refine Eq.trans ?_ (saved.outer i needed)
  unfold live at needed
  apply stable.outside <;> omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
