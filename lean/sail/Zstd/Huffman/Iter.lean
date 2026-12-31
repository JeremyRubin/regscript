import Zstd.Huffman.IterSite
import Zstd.Huffman.IterAdvance

/-! From the direct output branch of a validated command to the next
    sequence or the final literal request. A truncated Huffman stream
    unwinds even if the reader has already emitted some of the bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier Emit Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {v w u r t b : Registers}
  {m a z d initial : RAM} {q : SequenceStart} {cmd : CommandView}
  {n pos room src pc idx width fuel : Nat} {tree : Zstd.Huffman} {ss : List Segment}
  {body : List WordEncoding.Byte} {bytes : ByteArray}

theorem LoopFrame.iterCoded (ctx : LoopFrame domain v m w u a)
    (runs : Block.IterRuns) (h : LiteralEntry domain v m body)
    (link : v 1 = address pc) (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (away : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (region : Block.Region domain u initial (v 10))
    (lo : v 11 ≤ u 11) (hi : u 11+u 12 ≤ v 11+v 12)
    (capacity : pos+n+room ≤ v 14) (lit : cmd.literals ≤ n)
    (minimum : 3 ≤ cmd.length) (len : cmd.length ≤ room)
    (dist : 0 < cmd.distance) (backed : cmd.distance ≤ pos+cmd.literals)
    (regs : Block.CopyRegs u r (v 10) room n (q.count-1) cmd pos)
    (mem : RestartSlots domain v u (frameRAM v a) z (cmd.next q) cmd.history src 2 n pos)
    (queue : Queue domain z (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1214) r z) :
    Link.ThroughMemory text domain
      (Block.CodedStep domain v u (frameRAM v a) z q cmd pos room src pc tree width
        (copy .empty cmd.literals ss)) s := by
  obtain ⟨site,out⟩ := ctx.codedSite (q := q) h buffers away capacity lit regs mem
  have remain : n = remaining ss := mem.remaining.symm.trans queue.count
  have start := Block.iterLiterals (tree := tree) (ss := ss) (idx := idx) (width := width)
    runs hit site (by rw [regs.stack,regs.frame]; exact queue) out (by omega) regs.page regs.width
  rw [regs.stack,regs.frame] at start
  obtain ⟨k,t,d,keep,changes,spill,result⟩ := start
  cases read : copy .empty cmd.literals ss with
  | none =>
    rw [read] at result
    exact .done (ctx.unwind h.toDirectEntry link (keep.fixed regs.toFixed)
      (changes.saved ctx h mem.saved) result)
  | some pair =>
    obtain ⟨bytes,rest⟩ := pair
    rw [read] at result
    obtain ⟨dst,written,⟨j,next⟩,matchPC⟩ := result
    have above : r 2+188 ≤ v 13 := by
      have := regs.stack
      have := ctx.input.top
      have := ctx.call.sp
      have := h.innerTop
      have := h.top
      have := h.outputAbove
      omega
    have inputs := keep.matchInput (q := q) h buffers capacity lit minimum len dist backed
      regs site above dst
    have run := Block.zstdCopyMatch matchPC inputs (by
      rw [keep 2 (by decide),regs.stack,keep 22 (by decide),regs.literal]
      exact spill)
    rw [keep 2 (by decide),regs.stack] at run
    have total := copy_remaining read
    have fits : pos+cmd.size ≤ v 14 := by unfold CommandView.size; omega
    exact run.map fun _ done => ctx.codedAdvance h space buffers away region lo hi fits
      len (by omega) dist backed regs mem (by omega) keep changes written next done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
