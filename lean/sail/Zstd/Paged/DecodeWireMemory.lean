import Zstd.Paged.DecodeWireLiteral

/-! Returning from an uncoded emit preserves all decoder saves, the
    cross-block entropy state, and the planner table. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {o : Output} {start count x : Nat} {input : ByteArray} {aux : Carry}
  {seed b : RAM} {c : Zstd.Cursor} {out made : Zstd.Bytes} {block : Zstd.Decoded}

theorem keepsLiteral {data len bound : Nat} (nest : Nested w t data len count x bound)
    (plain : kind x ≠ 2)
    (kept : Literal.Outside t o (callRAM w z data x) b) : Keeps w o z b := by
  have := (nest.literals plain).2.1
  have := nest.sp
  intro i stack pos slots buffer
  rw [kept i (by unfold Emit.sp; omega) (by omega) pos slots buffer,
    callRAM.keep _ _ _ _ _ (by omega)]

theorem Keeps.frame (same : Keeps w o z b) (ctx : Context domain mode v w)
    (space : Space domain v w o start input) (frame : Frame v w a z) :
    Frame v w a b := by
  have := ctx.bounds
  have := ctx.top
  have := space.ptr
  have := space.buffer
  exact frame.keep (fun i _ _ => same i (by omega) (by omega) (by omega) (by omega))
    (fun i _ _ => same i (by omega) (by omega) (by omega) (by omega)) ctx.room

theorem Keeps.marked (same : Keeps w o z b) (ctx : Context domain mode v w)
    (space : Space domain v w o start input) (lit : PlainBlock input c x block)
    (pos : Nat) : Marked o z b pos [block.trace] := by
  intro live i range
  have := ctx.bounds
  have := ctx.top
  have := space.ptr
  have := space.last live
  have sep := space.layout.bufferLast live
  unfold Output.lastBytes at sep
  simp only [Zstd.Native.locateBlocks,Zstd.Decoded.trace,lit.steps,Zstd.Native.locate,
    List.foldl_nil]
  exact read_same _ _ (fun j lo hi => same j (by omega) (by omega) (by omega) (by omega))

theorem Keeps.active (same : Keeps w o z b) (ctx : Context domain mode v w)
    (space : Space domain v w o start input) (stable : Stable w o aux)
    (act : Active o start input aux seed z c out) (lit : PlainBlock input c x block)
    (ok : Accepted x (input.size-c.offset) count (limit o.size out.size)) (plain : kind x ≠ 2)
    (hist : o.History b seed (Zstd.memory (out ++ block.literals)) (out.size+size x)) :
    Active o start input aux seed b block.next (out ++ block.literals) := by
  have := ctx.bounds
  have := ctx.top
  have := space.ptr
  have := space.above
  have := space.apart
  have := act.size
  have bound := ok.2 plain
  unfold limit at bound
  rw [lit.next]
  refine ⟨ok.1.endPtr,?_,?_,?_,stable act.entropy same⟩
  · rw [Array.size_append,lit.length]
    omega
  · rw [Array.size_append,lit.length]
    exact hist
  intro i hi
  rw [same _ (by omega) (by omega) (by omega) (by omega),act.bytes _ hi]

theorem Active.called {data : Nat} (act : Active o start input aux seed z c out)
    (ctx : Context domain mode v w) (space : Space domain v w o start input) :
    o.History (callRAM w z data x) seed (Zstd.memory out) out.size := by
  have := ctx.top
  have := ctx.bounds
  have := space.ptr
  have := space.buffer
  have := space.tape
  exact act.history.same (fun i _ _ => callRAM.keep _ _ _ _ i (by omega))
    (fun i _ _ => callRAM.keep _ _ _ _ i (by omega))
    (fun i _ _ => callRAM.keep _ _ _ _ i (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
