import Zstd.Huffman.FinishDrain

/-! With no sequences, emit all literals directly. Otherwise the
    final command must consume the bitstream before its residual
    literals can reach the same call. -/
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

theorem LoopFrame.emitCoded (ctx : LoopFrame domain v m w u a) (run : Emit.Runs)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (fit : remaining ss ≤ v 14)
    (saved : ReturnBytes v u (frameRAM v a) z)
    (output : LoopOutput domain v u z 0)
    (queue : Emit.Queue domain z (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss)
    (call : Block.Sequences.Emit u t (remaining ss) ZstdPC.block)
    (hit : Link.AtPC text domain s fuel ZstdPC.emit t z) :
    residentResult domain v pc
      (if remaining ss = v 14 then (drain .empty ss).map ByteArray.data else none) s := by
  have final : Block.FinalCall u t (remaining ss) :=
    ⟨call.toFixed,call.link,call.state,call.output,call.literals,call.count⟩
  have result := ctx.drainCoded (out := #[]) run h link space buffers apart
    (by simpa using fit) saved output queue (by simp) final hit
  simpa using result

theorem LoopFrame.finishCoded {q : SequenceStart} {hist : Nat × Nat × Nat} {src spill room : Nat}
    (ctx : LoopFrame domain v m w u a) (run : Emit.Runs)
    (h : LiteralEntry domain v m body) (link : v 1 = address pc)
    (space : TablesStorage domain v m) (buffers : ResidentBuffers v)
    (apart : v 13+v 14 ≤ v 10 ∨ v 10+9216 ≤ v 13)
    (fit : out.size+remaining ss ≤ v 14)
    (mem : RestartSlots domain v u (frameRAM v a) z q hist src 2 (remaining ss) out.size spill)
    (queue : Emit.Queue domain z (Block.sp u+96) (u 10) (v 10) (v 11) (v 11+v 12)
      tree idx width ss)
    (bytes : ∀ i, i < out.size → out[i]? = some (z (v 13 + i)))
    (regs : Block.LoopRegs u b (v 10) room q)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1480) b z) :
    residentResult domain v pc
      (if q.left = 0 ∧ out.size+remaining ss = v 14 then
        (drain .empty ss).map fun final => out ++ final.data
       else none) s := by
  by_cases zero : q.left = 0
  · obtain ⟨t,call,entry⟩ := Block.zstdFinalEmit hit ctx.input.toStack regs.toFixed
      (regs.bits.trans zero) regs.frame regs.out mem.remaining queue.bound
    simp only [zero,true_and]
    exact ctx.drainCoded run h link space buffers apart fit mem.saved mem.out queue bytes call entry
  rw [if_neg (fun h => zero h.1)]
  obtain ⟨_,same,flag,back⟩ := Block.zstdFinalReject hit ctx.input.toStack ctx.call.link
    regs.toFixed mem.saved.spills (by rw [regs.bits]; exact zero)
  obtain ⟨r,preserved,result,done⟩ :=
    zstdAfterBlock h.toDirectEntry link ctx.args ctx.frame ctx.call same mem.saved.outer back
  rw [blockResult,if_pos flag] at result
  exact ⟨_,r,z,preserved,result,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
