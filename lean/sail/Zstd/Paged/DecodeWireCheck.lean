import Zstd.Paged.DecodeWireHeader

/-! The one-block wire result exposes precisely the two cursor updates
    and the last-block checks performed at the loop backedge. -/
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

theorem Active.checked (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (ok : one o input c out = some (block,made)) :
    Accepted x (input.size-c.offset) (count+1) (limit o.size out.size) ∧
    block.next.offset = c.offset+3+payload x ∧ block.last = (x%2 == 1) ∧
    (ZstdBounds.block 16384 out.size (limit o.size out.size) block.trace).complete ∧
    made.size = out.size +
      (ZstdBounds.block 16384 out.size (limit o.size out.size) block.trace).written := by
  simp [one,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,parsed,done,rendered,rfl⟩ := ok
  obtain ⟨accepted,next,last⟩ := act.shape eq parsed (count := count)
  rw [← Zstd.arrayCopy_eq] at rendered
  exact ⟨accepted,next,last,done,Zstd.block_size rendered _ _ done⟩

def run (o : Output) (input : ByteArray) (c : Zstd.Cursor) (out : Zstd.Bytes) (count : Nat) :=
  Zstd.runBlocks Zstd.wire (some o.slot) 16384 input c out (o.size-out.size) count

theorem run.step (o : Output) (input : ByteArray) (c : Zstd.Cursor) (out : Zstd.Bytes) (count : Nat) :
    run o input c out (count+1) = (one o input c out).bind fun (b,made) => do
      let report := ZstdBounds.block 16384 out.size (limit o.size out.size) b.trace
      if b.last then
        guard (b.next.offset = input.size ∧ report.written = o.size-out.size)
        return ⟨made,[b.trace]⟩
      let rest ← Zstd.runBlocks Zstd.wire (some o.slot) 16384 input b.next made
        (o.size-out.size-report.written) count
      return ⟨rest.output,b.trace::rest.trace⟩ := by
  rw [run,Zstd.runBlocks,Nat.min_comm,one]
  simp only [limit,Option.isSome_some,bind,Option.bind_assoc,pure]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
