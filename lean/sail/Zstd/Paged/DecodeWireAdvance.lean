import Zstd.Paged.DecodeWireCheck

/-! Normalize the wire recursion to the branch conditions in Continue.
    In particular, a last block is accepted iff both cursors end
    exactly at the respective lengths. -/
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

theorem run.failed (bad : one o input c out = none) :
    run o input c out (count+1) = none := by
  rw [run.step,bad]
  rfl

theorem run.invalid (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (bad : ¬Accepted x (input.size-c.offset) (count+1) (limit o.size out.size)) :
    run o input c out (count+1) = none := by
  apply run.failed
  cases h : one o input c out with
  | none => rfl
  | some pair =>
    obtain ⟨b,made⟩ := pair
    exact False.elim (bad (act.checked eq h (count := count)).1)

theorem run.accepted (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset)) (ok : one o input c out = some (block,made))
    (count : Nat) :
    run o input c out (count+1) =
      if x%2 = 0 then
        (run o input block.next made count).map (fun r => ⟨r.output,block.trace::r.trace⟩)
      else if remaining (input.size-c.offset) x = 0 ∧ made.size = o.size then
        some ⟨made,[block.trace]⟩
      else none := by
  obtain ⟨accepted,next,last,_,length⟩ := act.checked eq ok (count := count)
  have := act.size
  have := accepted.1.bytes
  have := accepted.1.2.1
  rw [run.step,ok]
  simp only [Option.bind_some,last]
  by_cases more : x%2 = 0
  · rw [if_pos more,if_neg (by simp [more])]
    unfold run
    rw [show o.size-made.size = o.size-out.size-
      (ZstdBounds.block 16384 out.size (limit o.size out.size) block.trace).written by omega]
    cases Zstd.runBlocks Zstd.wire (some o.slot) 16384 input block.next made
      (o.size-out.size-(ZstdBounds.block 16384 out.size (limit o.size out.size) block.trace).written)
      count <;> rfl
  rw [if_neg more,if_pos (by simp [show x%2 = 1 by omega])]
  unfold remaining
  simp only [guard]
  split
  · rename_i complete
    rw [if_pos (by omega)]
    rfl
  · rw [if_neg (by omega)]
    rfl

def Outcome (domain : Nat → Prop) (mode : Mode) (v w : Registers) (a : RAM)
    (o : Output) (seed z : RAM) (out : Zstd.Bytes) (result : Option Zstd.Result)
    (s : Cpu) (ds : List Delivery) :=
  match result with
  | none => Back domain mode v w a 0 s
  | some r => ∃ b, BackAt domain mode v w a b 1 s ∧ r.output.size = o.size ∧
    o.History b seed (Zstd.memory r.output) r.output.size ∧
    o.stream (Zstd.memory out) out.size ++ ds = o.stream (Zstd.memory r.output) r.output.size ∧
    Marked o z b out.size r.trace

theorem Outcome.cons {ds tail : List Delivery} {result : Option Zstd.Result}
    (rest : Outcome domain mode v w a o seed b made result s tail)
    (stream : o.stream (Zstd.memory out) out.size ++ ds = o.stream (Zstd.memory made) made.size)
    (marked : Marked o z b out.size [block.trace])
    (complete : (ZstdBounds.block 16384 out.size (limit o.size out.size) block.trace).complete)
    (len : made.size = out.size +
      (ZstdBounds.block 16384 out.size (limit o.size out.size) block.trace).written) :
    Outcome domain mode v w a o seed z out
      (result.map (fun r => ⟨r.output,block.trace::r.trace⟩)) s (ds ++ tail) := by
  cases result with
  | none => exact rest
  | some r =>
    obtain ⟨m,ret,size,hist,pages,plan⟩ := rest
    refine ⟨m,ret,size,hist,?_,marked.cons plan complete len⟩
    rw [← List.append_assoc,stream]
    exact pages

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
