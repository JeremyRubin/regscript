import Zstd.Paged.HeaderMemory
import Zstd.Paged.Loop
import Zstd.Paged.Route
import Zstd.Paged.Drain
import Zstd.Huffman.InlinePart
import Zstd.Huffman.QueueInline

/-! An invalid sequence header returns false, a zero count jumps
    straight to literal emission, and otherwise execution enters the
    stateful loop with the validated states and remaining budget. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}


variable {o : Output} {seed b e : RAM} {tail : ByteArray} {p : Pending} {out : Zstd.Bytes}
  {recent : Zstd.Recent} {seq : Zstd.SeqState} {stream : Zstd.SeqStream}


def Finished (domain : Nat → Prop) (u : Registers) (work : Nat) (o : Output) (pc : Nat)
    (seed a : RAM) (out : Zstd.Bytes) (tail : ByteArray) (p : Pending) (seq : Zstd.SeqState)
    (s : Cpu) (ds : List Delivery) :=
  ∃ z, Sequences.Retained u work a z ∧ Loop.Result domain u work o pc seed z out p.count
    (cursorBlock o tail p out seq) s ds

theorem resume
    (ctx : Compressed domain u m work) (ls : Loop.Space domain u work o m pc)
    (h : Success domain u m work prior t a base tail p tree)
    (tape : o.start+o.tape.size ≤ work ∨ work+9216 ≤ o.start)
    (prev : Loop.Entropy domain u work m seq) (valid : seq.Valid)
    (history : o.History m seed (Zstd.memory out) out.size)
    (cap : out.size ≤ o.size) (bound : u 14 = Decode.limit o.size out.size)
    (steps : Tables.Result domain u work a p.count
      (Zstd.seqHeader Zstd.seqOps Zstd.bitRead tail p.count (u 14) seq) s) :
    ThroughPages domain o.visit o.arg (Finished domain u work o pc seed a out tail p seq) s := by
  have within := h.sequence.within
  have budgets : p.count+(u 14-p.count) ≤ 16384 ∧
      out.size+p.count+(u 14-p.count) ≤ o.size := by unfold Decode.limit at bound; omega
  obtain ⟨tabs,recent,positive⟩ := prev
  cases parsed : Zstd.seqHeader Zstd.seqOps Zstd.bitRead tail p.count (u 14) seq with
  | none =>
    rw [parsed] at steps
    obtain ⟨k,r,z,fixed,keep,exit⟩ := steps
    have fail : IterationFailure domain u z s := ⟨k,r,fixed,exit⟩
    apply (Loop.reject ls (h.spills ctx keep) fail seed out p.count).map
    intro back ds result
    refine ⟨z,keep,?_⟩
    simp only [cursorBlock,← bound,parsed,bind,Option.bind_none]
    exact result
  | some choice =>
    rw [parsed] at steps
    cases choice with
    | none =>
      obtain ⟨k,r,call,path⟩ := steps
      have keep : Sequences.Retained u work a a := fun _ _ _ _ _ _ _ _ => rfl
      have same := fromHeader ctx h.outside keep
      have next : Loop.Entropy domain u work a seq :=
        ⟨h.tables ctx tabs,same.offsets ctx recent,positive⟩
      have final := Loop.finalCall Drain.run ls (h.spills ctx keep) h.stored
        (same.history ctx ls.area tape history) (by omega) next call path
      apply final.map
      intro back ds result
      refine ⟨a,keep,?_⟩
      simp only [cursorBlock,← bound,parsed,bind,Option.bind_some]
      cases done : p.drain <;> rw [done] at result <;> exact result
    | some stream =>
      obtain ⟨pos,limit,bounds,size,k,r,z,regs,slots,flag,keep,path⟩ := steps
      have same := fromHeader ctx h.outside keep
      have pending := h.pending ctx keep
      have flags := headerBounds valid parsed
      have mem : Loop.Active domain u work o m seed z stream p out (u 14-p.count) seq.recent :=
        ⟨h.spills ctx keep,flags.1,flags.2.1,bounds,size,by omega,positive,budgets.1,budgets.2,
          ⟨slots,same.offsets ctx recent,pending.count,same.rom ctx ls.region.below ls.region.rom⟩,
          flag,pending,same.history ctx ls.area tape history⟩
      rw [← show Loop.dest stream.count = ZstdPC.block+958 from if_neg (by omega)] at path
      have route : Route.Runs := Route.execute (Emit.Inline.traverse Emit.Inline.part)
      apply (Loop.run route Drain.run ls mem regs path).map
      intro back ds result
      refine ⟨z,keep,?_⟩
      simp only [cursorBlock,← bound,parsed,bind,Option.bind_some]
      exact result
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
