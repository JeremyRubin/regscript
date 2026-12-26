import Zstd.Huffman.IterMatch

/-! The match spills a pointer and writes output. Advancing the
    sequence stores one word in the outer output descriptor. None
    of these writes overlap the literal queue. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier Emit Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {s : Cpu} {v w u r t b : Registers}
  {m a z d initial : RAM} {q : SequenceStart} {cmd : CommandView}
  {n pos room src pc idx width fuel : Nat} {tree : Zstd.Huffman} {ss : List Segment}
  {body : List WordEncoding.Byte} {bytes : ByteArray}

theorem LoopFrame.matchQueue (ctx : LoopFrame domain v m w u a)
    (h : LiteralEntry domain v m body) (space : TablesStorage domain v m)
    (buffers : ResidentBuffers v) (away : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (fits : pos+cmd.size ≤ v 14) (dist : 0 < cmd.distance)
    (queue : Queue domain d (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss) :
    Queue domain (storeLE (Block.matched v u d pos cmd) 4 (u 13+8) (pos+cmd.size))
      (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12) tree idx width ss := by
  have := ctx.input.top
  have := ctx.call.sp
  have := ctx.call.state
  have := ctx.call.output
  have := h.innerTop
  have := h.top
  have := h.dataAbove
  have := h.outputAbove
  have := space.above
  have := buffers.input
  apply queue.same
  all_goals
    intro i l b
    rw [store_outside _ _ _ _ _ (by omega)]
    exact Block.matched.keep _ _ _ _ dist i (by omega) (by omega)

theorem Block.matched.descriptor (changes : LiteralChanges (sp u) (v 13+pos) cmd.literals z d)
    (dist : 0 < cmd.distance) (above : sp u+188 ≤ v 13)
    (ptr : readLE z 8 (sp u+96) = src)
    (queue : Queue domain d (sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss) :
    readLE (matched v u d pos cmd) 8 (sp u+96) = src ∧
    readLE (matched v u d pos cmd) 4 (sp u+108) = remaining ss := by
  constructor
  · refine (read_same _ _ ?_).trans ptr
    intro i l b
    rw [matched.keep _ _ _ _ dist _ (by omega) (by omega)]
    exact changes i (by omega) (by omega) (by omega)
  exact (read_same _ _ fun i l b => matched.keep _ _ _ _ dist i (by omega)
    (by omega)).trans queue.count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
