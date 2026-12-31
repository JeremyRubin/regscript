import WalkExecAllBaseOperand
import WalkExecAllJoinBitsWrite
import ExecJoinBitsWords

/-! Both spans are short enough for exact 64-bit reads. Reject a low
  word that exceeds its allotted bits or a sum that overflows the word.
  The final width check belongs to write_uint. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {m : RAM} {lengths storage slots pos cursor fuel p q : Nat}
  {b shift width : UInt8} {work : Work} {calls : UInt32} {xs ys rest : Bytes}
  {policy uint writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.computeJoinBits
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (words : BaseOp.JoinWords (loadLinked e.text 0) sites.base)
    (shiftCode : BaseOp.JoinBitsShift (loadLinked e.text 0) sites.base uint)
    (store : Uint.Code (loadLinked e.text 0) uint writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+234) u m)
    (active : BaseOp.ByteCaller e.domain t u (e.start+258) m)
    (amount : u 11 = shift.toNat)
    (size : readLE m 1 (BaseOp.base t+1583) = width.toNat)
    (high : BaseSpan e t m 528 p xs) (low : BaseSpan e t m 8 q ys)
    (small : shift.toNat ≤ 64) (highBound : xs.length ≤ 8) (lowBound : ys.length ≤ 8) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((joinBitsOutput xs ys shift.toNat width.toNat).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  obtain ⟨_, _, live, off, left, right, next⟩ := words.run image hit active mapped amount
    high.pointer high.size low.pointer low.size high.borrow low.borrow highBound lowBound
  have fits (bs : Bytes) (bound : bs.length ≤ 8) : VM.unsigned bs < 2^64 :=
    Nat.lt_of_lt_of_le (VM.unsigned_lt bs) (Nat.pow_le_pow_right (by decide : 0 < 256) bound)
  have result := shiftCode.run handler.links.code handler.links.entry.toLayout image next live
    mapped off left right small (fits xs highBound) (fits ys lowBound) size
  rw [joinBitsOutput.split, if_neg (by omega)]
  split
  · rename_i valid
    rw [if_pos valid] at result
    obtain ⟨_, _, held, bound, link, machine, dest, value, len, big, call⟩ := result
    exact handler.writeJoinBits shiftCode store write ready caller abi call held bound link
      machine dest value len big (by have := width.toNat_lt; omega)
  rename_i invalid
  rw [if_neg invalid] at result
  exact ready.failBase handler.control handler.links caller result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
