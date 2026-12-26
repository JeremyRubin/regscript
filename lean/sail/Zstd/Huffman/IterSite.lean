import Zstd.Huffman.IterState

/-! Bounds and disjointness for one command. Only the output and
    stack are used to address new writes. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w u t r : Registers} {m a z : RAM}
  {q : SequenceStart} {cmd : CommandView} {pos room n src : Nat}
  {body : List WordEncoding.Byte}

theorem LoopFrame.codedSite (ctx : LoopFrame domain v m w u a)
    (h : LiteralEntry domain v m body) (buffers : ResidentBuffers v)
    (away : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (capacity : pos+n+room ≤ v 14) (lit : cmd.literals ≤ n)
    (regs : Block.CopyRegs u r (v 10) room n (q.count-1) cmd pos)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history src 2 n pos) :
    Block.CopyDispatchInput domain r z (v 13) pos cmd.literals ∧
    Targets domain (r 2+96) (r 18) (v 10) (v 11) (v 11+v 12) (v 13+pos) cmd.literals := by
  have := buffers.endPtr
  have := buffers.input
  have := h.outputAbove
  have := h.small
  have := h.fits 2
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.state
  have := h.innerTop
  have := h.top
  have := regs.stack
  have := regs.frame
  have := regs.out
  have := mem.out.fits
  have := regs.direct
  refine ⟨⟨regs.position,regs.literal,by omega,by omega,by omega,?_,?_,
      by omega,by omega,?_⟩,⟨by omega,?_,by omega,by omega⟩,by omega,by omega⟩
  · exact fun i l b => mem.out.mapped i (by omega) (by omega)
  · rw [regs.direct,Nat.add_zero,regs.out,mem.out.base]
  · exact fun i l b => ctx.input.mapped i (by omega) (by omega)
  exact fun i l b => h.buffer i (by omega) (by omega)

theorem Block.IterHeld.matchInput (keep : Block.IterHeld r t)
    (h : LiteralEntry domain v m body) (buffers : ResidentBuffers v)
    (capacity : pos+n+room ≤ v 14) (lit : cmd.literals ≤ n)
    (minimum : 3 ≤ cmd.length) (len : cmd.length ≤ room)
    (dist : 0 < cmd.distance) (backed : cmd.distance ≤ pos+cmd.literals)
    (regs : Block.CopyRegs u r (v 10) room n (q.count-1) cmd pos)
    (site : Block.CopyDispatchInput domain r z (v 13) pos cmd.literals)
    (above : r 2+188 ≤ v 13) (dst : t 12 = v 13+pos) :
    Block.CopyMatch.Input domain t (v 13+pos+cmd.literals) cmd.distance cmd.length := by
  have stk := keep 2 (by decide)
  have cnt := (keep 22 (by decide)).trans regs.literal
  have := site.top
  have := h.small
  have := buffers.endPtr
  refine ⟨by omega,fun i l b => site.stack i (by omega) (by omega),by rw [dst,cnt],
    (keep 23 (by decide)).trans regs.distance,(keep 21 (by decide)).trans regs.matchLen,
    dist,by omega,by omega,by omega,by omega,?_,by omega,?_,by omega⟩
  · rw [keep 8 (by decide)]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) site.out
  exact fun i l b => h.buffer i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
