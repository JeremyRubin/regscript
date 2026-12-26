import Zstd.Huffman.IterQueue

/-! A successful linked match rejoins the standard loop update.
    The count in the residual queue is the new literal budget. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier Emit Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {v w u r t b : Registers}
  {m a z d initial : RAM} {q : SequenceStart} {cmd : CommandView}
  {n pos room src pc idx width fuel : Nat} {tree : Zstd.Huffman} {ss : List Segment}
  {body : List WordEncoding.Byte} {bytes : ByteArray}

theorem LoopFrame.codedAdvance (ctx : LoopFrame domain v m w u a)
    (h : LiteralEntry domain v m body)
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (away : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (region : Block.Region domain u initial (v 10))
    (lo : v 11 ≤ u 11) (hi : u 11+u 12 ≤ v 11+v 12)
    (fits : pos+cmd.size ≤ v 14) (len : cmd.length ≤ room) (limit : room ≤ v 14)
    (dist : 0 < cmd.distance) (backed : cmd.distance ≤ pos+cmd.literals)
    (regs : Block.CopyRegs u r (v 10) room n (q.count-1) cmd pos)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history src 2 n pos)
    (rest : remaining ss = n-cmd.literals)
    (keep : Block.IterHeld r t)
    (changes : Block.LiteralChanges (Block.sp u) (v 13+pos) cmd.literals z d)
    (written : Appended .empty bytes d (v 13+pos) cmd.literals)
    (queue : Queue domain d (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss)
    (result : Block.CopyMatch.Done domain t (Block.matched v u d pos cmd) s) :
    Block.CodedStep domain v u (frameRAM v a) z q cmd pos room src pc tree width
      (some (bytes,ss)) s := by
  obtain ⟨k,b,held,dst,size,go⟩ := result
  rw [keep 8 (by decide),regs.out] at dst
  rw [keep 22 (by decide),regs.literal,keep 21 (by decide),regs.matchLen] at size
  have above : Block.sp u+188 ≤ v 13 := by
    have := ctx.input.top
    have := ctx.call.sp
    have := h.innerTop
    have := h.top
    have := h.outputAbove
    omega
  have := h.dataAbove
  have := buffers.input
  obtain ⟨ptr,cnt⟩ := Block.matched.descriptor changes dist above mem.ptr queue
  obtain ⟨position,cb,bits,slots,same⟩ := ctx.iterSlots h.toDirectEntry space.above
    (by omega) h.outputAbove (by omega) buffers.work region fits mem
    (Block.matched.changes changes dist fits) ptr (cnt.trans rest)
  obtain ⟨j,ready,done⟩ := ctx.advance (q := q) h.toDirectEntry fits len limit regs
    (keep.matchHeld held) dst size position cb bits go
  obtain ⟨append,output⟩ := Block.matched.output changes dist backed above written
    (fun i lower => same i (Nat.le_trans h.outputAbove lower))
  refine ⟨_,j,_,idx,ready,?_,ctx.matchQueue h space buffers away fits dist queue,append,output,done⟩
  rw [rest]
  exact slots

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
