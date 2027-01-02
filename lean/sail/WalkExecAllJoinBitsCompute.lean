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
  {b l r shift : UInt8} {work : Work} {calls : UInt32} {xs ys rest : Bytes}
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
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+174) u m)
    (active : BaseOp.Writer e.domain t u (e.start+273) m)
    (fields : BaseOp.JoinFields u l r shift)
    (amount : readLE m 1 (BaseOp.base t+1559) = (shift%128).toNat)
    (leftLen : u 12 = xs.length) (rightLen : u 13 = ys.length)
    (high : BaseSpan e t m 528 p xs) (low : BaseSpan e t m 8 q ys)
    (small : (shift%128).toNat ≤ 64) (highBound : xs.length ≤ 8) (lowBound : ys.length ≤ 8) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((joinBitsOutput xs ys (shift%128).toNat (BaseOp.joinWidth l r shift).toNat).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  obtain ⟨_, v, live, saved, left, right, next⟩ := words.run image hit active mapped
    high.pointer leftLen low.pointer rightLen high.borrow low.borrow highBound lowBound
  have retained : BaseOp.JoinFields v l r shift :=
    ⟨(saved 18 (by decide) (by decide)).trans fields.raw,
      (saved 19 (by decide) (by decide)).trans fields.high,
      (saved 20 (by decide) (by decide)).trans fields.low⟩
  have fits (bs : Bytes) (bound : bs.length ≤ 8) : VM.unsigned bs < 2^64 :=
    Nat.lt_of_lt_of_le (VM.unsigned_lt bs) (Nat.pow_le_pow_right (by decide : 0 < 256) bound)
  have result := shiftCode.run handler.links.code handler.links.entry.toLayout image next live
    mapped retained amount left right small (fits xs highBound) (fits ys lowBound)
  rw [joinBitsOutput.split, if_neg (by omega)]
  split
  · rename_i valid
    rw [if_pos valid] at result
    obtain ⟨_, _, held, bound, link, machine, dest, value, len, big, call⟩ := result
    exact handler.writeJoinBits shiftCode store write ready caller abi call held bound link
      machine dest value len big (BaseOp.JoinBitsShift.widthBounds l r shift)
  rename_i invalid
  rw [if_neg invalid] at result
  exact ready.failBase handler.control handler.links caller result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
