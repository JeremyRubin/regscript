import Zstd.Paged.DecodeWireHeader
import Zstd.Paged.PendingSplit

/-! P2 consumes the literal source as each sequence requests bytes.
    A block can end before the output is full. Subsequent blocks need
    the resulting entropy state and the planner needs the exact trace. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Zstd (Bytes Tables States Recent SeqState seqLoop seqStep seqOps bitRead wireCopy)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def cursorLoop (o : Output) (input : ByteArray) (tables : Tables) (states : States)
    (left : Nat) (p : Pending) (out : Bytes) (room : Nat) (recent : Recent) :
    Nat → Option (Bytes × SeqState × List ZstdBounds.Sequence)
  | 0 => do
    guard (left = 0)
    let final ← p.drain
    return (out ++ final.data,⟨some tables,recent⟩,[])
  | k+1 => do
    let cmd ← seqStep seqOps bitRead input tables states left p.count room recent k
    let (bytes,rest) ← p.take cmd.step.literals
    let made ← wireCopy (some o.slot) (out ++ bytes.data) cmd.step.distance cmd.step.length
    let (result,state,steps) ← cursorLoop o input tables cmd.states cmd.left rest made
      (room-cmd.step.length) cmd.recent k
    return (result,state,cmd.step::steps)

def cursorBlock (o : Output) (tail : ByteArray) (p : Pending) (out : Bytes) (prior : SeqState) :
    Option (Bytes × SeqState × List ZstdBounds.Sequence) := do
  let bound := Decode.limit o.size out.size
  let some stream ← Zstd.seqHeader seqOps bitRead tail p.count bound prior |
    return (out ++ (← p.drain).data,prior,[])
  cursorLoop o stream.input stream.tables stream.states stream.left p out (bound-p.count)
    prior.recent stream.count

variable {o : Output} {input tail data : ByteArray} {p : Pending} {out lit : Bytes}
  {tables : Tables} {states : States} {recent : Recent} {prior : SeqState}
  {count left room used : Nat}

theorem cursorLoop_reject (valid : tables.Valid) (indices : states.InRange tables)
    (bad : p.drain = none) :
    cursorLoop o input tables states left p out room recent count = none := by
  induction count generalizing states left p out room recent with
  | zero =>
    by_cases empty : left = 0 <;> simp [cursorLoop,bad,guard,empty] <;> rfl
  | succ k ih =>
    rw [cursorLoop]
    cases read : seqStep seqOps bitRead input tables states left p.count room recent k with
    | none => rfl
    | some cmd =>
      have it := Zstd.Sequence.iteration valid indices read
      simp only [bind,Option.bind_some]
      cases copied : p.take cmd.step.literals with
      | none => rfl
      | some pair =>
        obtain ⟨bytes,rest⟩ := pair
        rw [Pending.split it.literals,copied,Option.bind_some] at bad
        have fail : rest.drain = none := by simpa using bad
        simp only [Option.bind_some]
        cases wireCopy (some o.slot) (out ++ bytes.data) cmd.step.distance cmd.step.length with
        | none => rfl
        | some made =>
          simp only [Option.bind_some,ih it.states fail,Option.bind_none]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
