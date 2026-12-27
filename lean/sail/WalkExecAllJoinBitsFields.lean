import WalkExecAllBaseFetch
import WalkExecAllJoinBitsCompute
import ExecJoinBitsRead

/-! Once both selectors resolve, the descriptor slots and the two
  field bytes are disjoint. A short circuit can stop the reader
  before the end of the instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {l r shift width : UInt8} {uint p i : Nat} {ys : Bytes}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.rejectBase
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b args rest s w t q m (Batch.unitCost work) (calls+1))
    (same : ∀ i, (i < BaseOp.base t ∨ t 2 ≤ i) → (i < t 11+16 ∨ t 11+24 ≤ i) → h i = m i)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+248) h false) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s none
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have := initial.abi.sp
  have := initial.abi.reader
  have := initial.active.stack.top
  have changed : ReadStep e.v h m := fun i area rd _ => same i (by omega) (by omega)
  have caller := initial.caller.keep (a := h) (fun i live => same i (by omega) (by omega))
  have status := baseStatus handler.links caller answer
  have finish := handler.control.finish
  have failed := status.failed finish.status finish.image (by decide) (by decide)
  exact Link.ThroughMemory.done (paid.before.reject ⟨_, changed.range.trans before.control.range,
    failed.free finish.status finish.exit finish.image⟩)

theorem BaseHandler.joinFields
    (code : BaseOp.JoinRead (loadLinked e.text 0) sites.base sites.byte sites.operand)
    (words : BaseOp.JoinWords (loadLinked e.text 0) sites.base)
    (shiftCode : BaseOp.JoinBitsShift (loadLinked e.text 0) sites.base uint)
    (store : Uint.Code (loadLinked e.text 0) uint writer)
    (write : StepWriter e lengths storage writer)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ([l,r,shift,width]++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b [l,r,shift,width] rest s w t q m
      (Batch.unitCost work) (calls+1))
    (same : ∀ i, (i < BaseOp.base t ∨ t 2 ≤ i) → (i < t 11+16 ∨ t 11+24 ≤ i) → h i = m i)
    (input : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir))
      (pos+1+([l,r,shift,width]++rest).length) h (shift::width::rest))
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+180) u h)
    (active : BaseOp.ByteCaller e.domain t u (e.start+248) h)
    (one : u 10 = 1)
    (high : BaseSpan e t h 536 p xs) (low : BaseSpan e t h 16 i ys) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((joinBitsOutput xs ys shift.toNat width.toNat).bind (writeValue (dispatchState st) b))
      (e.live (invariant e (Cells e lengths storage)) k (pos+5) rest) := by
  have entry := handler.ctrl.entry
  obtain ⟨mapped, above, _, apart⟩ := initial.readerSpace entry handler.space
  have result := code.run handler.links.entry.toLayout handler.links.leaf hit active mapped above
    initial.header initial.wire apart input high.size low.size
  have := active.stack.top
  have keep {mem : RAM} (changes : BaseOp.JoinScratch t mem h)
      (j : Nat) (area : j < BaseOp.base t ∨ t 2 ≤ j) (rd : j < t 11+16 ∨ t 11+24 ≤ j) :
      mem j = m j := (changes j (by omega) rd).trans (same j area rd)
  by_cases bad : 8 < xs.length ∨ 8 < ys.length ∨ 64 < shift.toNat
  · rw [if_pos (.inr bad)] at result
    obtain ⟨_, changed, answer⟩ := result
    rw [joinBitsOutput.split, if_pos bad]
    exact handler.rejectBase paid before initial (keep changed) answer
  rw [if_neg (by omega)] at result
  obtain ⟨mem, _, _, changed, tail, held, amount, size, next⟩ := result
  obtain ⟨_, spills, ready⟩ := initial.readState entry handler.space handler.arena handler.origin
    before paid (keep changed) tail
  have unchanged (j : Nat) (area : j < BaseOp.base t ∨ t 2 ≤ j)
      (rd : j < t 11+16 ∨ t 11+24 ≤ j) : mem j = h j := changed j (by omega) rd
  exact handler.computeJoinBits words shiftCode store write ready (initial.caller.keep spills)
    initial.abi mapped next held amount size
    (high.keep (fun j lo hi => changed j (by omega) (by omega)) unchanged)
    (low.keep (fun j lo hi => changed j (by omega) (by omega)) unchanged)
    (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
