import Zstd.Paged.LoopCount
import Zstd.Paged.LoopSlots
import Zstd.Paged.LoopExit

/-! A successful command first updates only the bit and history
    slots. Its pending literals and circular output still refer to
    exactly the bytes live at the head of the loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

def request (stream : Zstd.SeqStream) (p : Pending) (room : Nat) (recent : Zstd.Recent) :=
  Zstd.seqStep Zstd.seqOps Zstd.bitRead stream.input stream.tables stream.states stream.left
    p.count room recent (stream.count-1)

def prepend (step : ZstdBounds.Sequence)
    (result : Zstd.Bytes × Zstd.SeqState × List ZstdBounds.Sequence) :=
  (result.1,result.2.1,step::result.2.2)

theorem decode.cons (o : Output) (stream : Zstd.SeqStream) (p : Pending) (out : Zstd.Bytes)
    (room : Nat) (recent : Zstd.Recent) (live : 0 < stream.count) :
    decode o stream p out room recent = (do
      let cmd ← request stream p room recent
      let (made,rest) ← Route.run o p out cmd.step
      (decode o (Iter.next stream cmd) rest made (room-cmd.step.length) cmd.recent).map
        (prepend cmd.step)) := by
  unfold decode request
  cases eq : stream.count with
  | zero => omega
  | succ k =>
    simp only [cursorLoop,Route.run,Iter.next,eq,bind,pure,Option.bind_assoc,
      Option.bind_some,Option.map_eq_bind,Nat.add_sub_cancel]
    rfl

theorem Active.input (mem : Active domain u work o base seed m stream p out room recent)
    (h : Space domain u work o initial pc)
    (regs : Iter.Regs u b work room p.count (stream.count-1) cmd)
    (keep : Iter.Kept u m a) (fitting : cmd.step.literals ≤ p.count)
    (live : 3 ≤ cmd.step.length) (bound : cmd.step.length ≤ room)
    (hit : Link.AtPC text domain s k (ZstdPC.block+1182) b a) :
    Route.Input domain o b a seed work (u 11) (u 11+u 12) p out cmd.step := by
  have := h.region.input.top
  have := h.region.frame
  have := h.area.record
  have := h.area.workspace
  have := h.area.buffer
  have := h.area.tape
  have := h.area.input
  have := mem.fit
  have := mem.cap
  refine ⟨Route.fixedFits hit regs.toFixed h.region.input.fits,?_,?_,?_,fitting,
    by omega,by omega,by omega,regs.out.trans h.ptr,regs.available,regs.literal,
    regs.matchLen,regs.distance,regs.page,regs.width⟩
  · rw [regs.stack,regs.frame]; exact h.area
  · apply mem.history.same
    all_goals exact fun i lo hi => keep i (by omega) (by omega) (by omega)
  rw [regs.stack,regs.frame]
  apply mem.stored.same
  all_goals exact fun i lo hi => keep i (by omega) (by omega) (by omega)

theorem preparedWrite (h : Space domain u work o initial pc)
    (keep : Iter.Kept u m a) (written : Route.Written o a z out.size cmd.step) :
    Route.Written o m z out.size cmd.step := by
  intro enabled i inside
  have := h.area.last enabled
  have := h.area.record
  have := h.area.state
  rw [written enabled i inside]
  rw [show readLE a 2 (o.last+2 * i) = readLE m 2 (o.last+2 * i) from
    read_same _ _ fun p lo hi => keep p (by omega) (by omega) (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
