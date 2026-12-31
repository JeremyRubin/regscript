import Zstd.Paged.Tables
import Zstd.Paged.LoopFinal

/-! A terminal match leaves the pending suffix live but requires an
    empty reverse bitstream. A successful drain retains all three
    installed tables and the most recent repeat distances. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

theorem finish (drain : Drain.Runs) (h : Space domain u work o initial pc)
    (mem : Active domain u work o base seed m stream p out room recent)
    (regs : LoopRegs u b work room (Tables.project stream)) (last : stream.count = 0)
    (hit : Link.AtPC text domain s k (ZstdPC.block+1480) b m) :
    ThroughPages domain o.visit o.arg
      (Result domain u work o pc seed m out p.count (decode o stream p out room recent)) s := by
  have count := mem.fit
  have cap := mem.cap
  have bits : b 31 = stream.left := regs.bits
  rw [decode,last,cursorLoop]
  by_cases empty : stream.left = 0
  case neg =>
    rw [guard,if_neg empty]
    obtain ⟨t,same,status,path⟩ := zstdFinalReject (m := base) hit h.region.input.toStack h.link
      regs.toFixed (fun i l b => mem.spills i l b) (by omega)
    exact .done ⟨_,t,m,same,path,fun _ _ _ _ _ _ _ => rfl,status⟩
  obtain ⟨r,call,entry⟩ := zstdFinalEmit hit h.region.input.toStack regs.toFixed (by omega)
    regs.frame regs.out mem.stored.count (by omega)
  have entropy : Entropy domain u work m ⟨some stream.tables,recent⟩ :=
    ⟨Tables.Prior.next (stream := stream) recent mem.slots.state mem.flag,mem.slots.history,mem.positive⟩
  have final := finalCall drain h mem.spills mem.stored mem.history (by omega) entropy
    ⟨call.toFixed,call.link,call.state,call.output,call.literals,call.count⟩ entry
  rw [guard,if_pos empty]
  cases taken : p.drain <;> rw [taken] at final <;> exact final

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
