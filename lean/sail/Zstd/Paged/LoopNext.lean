import Zstd.Paged.LoopRequest
import RegScript.Zstd.Sequence.Iteration

/-! A successful route leaves exactly the unconsumed literals.
    Subtract the match length from its separate budget, retaining
    a bound on the size of the eventual block suffix. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

def Progress (domain : Nat → Prop) (u : Registers) (work : Nat) (o : Output) (pc : Nat)
    (base seed m : RAM) (stream : Zstd.SeqStream) (p : Pending) (out : Zstd.Bytes)
    (room : Nat) (recent : Zstd.Recent) (s : Cpu) (pages : List Delivery) :=
  (decode o stream p out room recent = none ∧ Result domain u work o pc seed m out p.count none s pages) ∨
  ∃ (cmd : Zstd.Command) (made : Zstd.Bytes) (rest : Pending) (k : Nat) (r : Registers) (a : RAM),
    decode o stream p out room recent =
      (decode o (Iter.next stream cmd) rest made (room-cmd.step.length) cmd.recent).map
        (prepend cmd.step) ∧
    made.size = out.size+cmd.step.literals+cmd.step.length ∧ rest.count = p.count-cmd.step.literals ∧
    Active domain u work o base seed a (Iter.next stream cmd) rest made (room-cmd.step.length)
      cmd.recent ∧
    LoopRegs u r work (room-cmd.step.length) (Tables.project (Iter.next stream cmd)) ∧
    Outside u o m a ∧ Route.Written o m a out.size cmd.step ∧
    o.stream (Zstd.memory out) out.size ++ pages = o.stream (Zstd.memory made) made.size ∧
    Link.AtPC text domain s k (dest (Iter.next stream cmd).count) r a

private theorem residual (fit : cmd.step.literals ≤ p.count)
    (run : Route.run o p out cmd.step = some (made,rest)) :
    cmd.step.literals + rest.count = p.count := by
  simp [Route.run,Option.bind_eq_some_iff] at run
  obtain ⟨buf,tail,taken,_,_,_,rfl⟩ := run
  exact Pending.residual fit taken

theorem success (h : Space domain u work o initial pc)
    (mem : Active domain u work o base seed m stream p out room recent)
    (live : 0 < stream.count) (req : request stream p room recent = some cmd)
    (ok : Route.run o p out cmd.step = some (made,rest))
    (regs : Iter.After u t work room (stream.count-1) cmd)
    (slots : Iter.Slots domain u work a (Tables.project (Iter.next stream cmd)) cmd.recent p.count)
    (spill : readLE a 8 (sp u+40) = cmd.left) (kept : Iter.Kept u m a)
    (hold : Route.Changes (sp u) o a z)
    (hit : Resume domain s (ZstdPC.block+954) t z)
    (size : made.size = out.size+cmd.step.literals+cmd.step.length)
    (stored : rest.Stored domain (sp u) (u 10) work (u 11) (u 11+u 12) z)
    (history : o.History z seed (Zstd.memory made) made.size)
    {pages : List Delivery}
    (streamed : o.stream (Zstd.memory out) out.size ++ pages = o.stream (Zstd.memory made) made.size)
    (written : Route.Written o a z out.size cmd.step) :
    Progress domain u work o pc base seed m stream p out room recent s pages := by
  have it := Zstd.Sequence.iteration mem.valid mem.indices req
  have small := mem.fit
  have cap := mem.cap
  have le := it.length
  have count := residual it.literals ok
  have stable' := stable h hold
  have outside := (iterationOutside o kept).trans (routeOutside hold)
  obtain ⟨fuel,next,ready,go⟩ := countdown h regs (stable'.spill spill) le (by omega) hit
  refine .inr ⟨cmd,made,rest,fuel,next,z,?_,size,by omega,?_,ready,outside,
    preparedWrite h kept written,streamed,go⟩
  · rw [decode.cons _ _ _ _ _ _ live,req]
    simp only [bind,Option.bind_some,ok]
  exact ⟨outside.spills h mem.spills,mem.valid,it.states,
    ⟨it.states.1,it.states.2.1,it.states.2.2,Nat.le_trans it.left mem.bounds.remaining⟩,
    mem.size,Nat.le_trans (Nat.sub_le _ _) mem.count,it.distance ▸ it.positive,by omega,by omega,
    stable'.slots h slots stored,stable'.flag h kept mem.flag,stored,history⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
