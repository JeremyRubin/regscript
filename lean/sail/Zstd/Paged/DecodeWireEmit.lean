import Zstd.Paged.DecodeWireMemory

/-! The outer decoder dispatches compressed blocks to compressed_block.
    Raw and RLE payloads run directly through the linked emit loop. -/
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

private theorem raw (ctx : Context domain mode v w)
    (space : Space domain v w o start input) (stable : Stable w o aux)
    (frame : Frame v w a z) (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (ok : Accepted x (input.size-c.offset) count (limit o.size out.size))
    (plain : kind x ≠ 2)
    (nest : Nested w t (start+c.offset) (input.size-c.offset) count x (limit o.size out.size))
    (hit : Link.AtPC text domain s fuel ZstdPC.emit t (callRAM w z (start+c.offset) x)) :
    ThroughPages domain o.visit o.arg
      (NestedReturn domain v w t a x (WireEffect o start input aux seed z c out)) s := by
  obtain ⟨block,oneOk,lit⟩ := plainOne act eq ok plain
  have length := (nest.literals plain).2.2
  have := ctx.bounds
  have := ctx.top
  have := space.above
  have := space.tape
  have := nest.sp
  have := act.size
  have bound := ok.2 plain
  unfold limit at bound
  have prior (i : Nat) (hi : i < out.size) :
      Zstd.memory out i = Zstd.memory (out ++ block.literals) i := by
    rw [Zstd.memory,Zstd.memory,Array.getElem?_append_left hi]
  have hist := (act.called (x := x) (data := start+c.offset) ctx space).congr prior
  apply (literalPlainRun hit (space.literalRegion ctx nest plain hit) nest.link
    (by omega) (by omega) hist (lit.literal ctx space act ok plain nest) (by omega)).map
  rintro back ds ⟨k,r,b,hold,status,path,kept,done,stream,_⟩
  have same := keepsLiteral nest plain kept
  rw [length] at done stream
  have active := same.active (aux := aux) ctx space stable act lit ok plain done
  refine ⟨k,r,b,_,hold,same.frame ctx space frame,fun _ => active.position space,?_,path⟩
  unfold WireEffect
  rw [oneOk]
  refine ⟨status,rfl,active,?_,same.marked ctx space lit _⟩
  rw [Array.size_append,lit.length,o.stream_congr prior,stream]

theorem wireStep (ctx : Context domain mode v w)
    (space : Space domain v w o start input) (stable : Stable w o aux)
    (frame : Frame v w a z) (act : Active o start input aux seed z c out)
    (exec : RunsCompressed domain v w o start input aux seed a)
    (loop : Loop w t (start+c.offset) (input.size-c.offset) count) (small : count ≤ 4000000)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t z) :
    ThroughPages domain o.visit o.arg
      (Step domain mode v w a (start+c.offset) (input.size-c.offset) count
        (readLE z 3 (start+c.offset)) (limit (v 14) out.size)
        (WireEffect o start input aux seed z c out)) s := by
  apply step ctx frame (act.position space) loop (act.span space) small hit
  intro x bound back k r ok nest call
  by_cases coded : kind x = 2
  · rw [blockPC,if_pos coded,callRAM,if_pos coded] at call
    exact exec frame act ok coded nest call
  rw [blockPC,if_neg coded] at call
  unfold bound at nest ok
  rw [← space.size] at nest ok
  exact raw (aux := aux) ctx space stable frame act rfl ok coded nest call

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
