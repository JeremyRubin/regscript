import WalkExecAllReductionModel
import WalkExecAllDigitsFinish
import WalkExecAllBaseSource
import ExecDigitsChargeCheck
import ExecReductionWrite

/-! A reduction writes one to eight bytes through the shared base
  writer, or rejects directly on overflow. -/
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

variable {l r flags : UInt8} {total p i : Nat} {ys : Bytes}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.writeReduction
    (output : BaseOp.ReductionWrite (loadLinked e.text 0) sites.base)
    (store : BaseOp.DigitsWrite (loadLinked e.text 0) sites.base writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+670) u m)
    (active : BaseOp.Writer e.domain t u (e.start+258) m)
    (value : u 12 = total) (flag : u 10 = flags.toNat) (bound : total < 2^32) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (((uintOutput total (flags.toNat%8+1)).map List.reverse).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have := active.stack.top
  have := abi.sp
  obtain ⟨_, _, mem, held, changed, out⟩ := output.run image hit active mapped value flag bound
  have current := ready.scratch (z := mem) entry handler.space handler.arena handler.origin
    (fun i area => changed i (by omega))
  have saved := caller.keep (a := mem) (fun i live => changed i (by omega))
  have width : flags.toNat%8+1 ≤ 8 := by omega
  unfold uintOutput
  by_cases fits : total < 256^(flags.toNat%8+1)
  · rw [if_pos fits] at out
    obtain ⟨addr, size, borrow, next⟩ := out
    obtain ⟨_, call⟩ := store.prepare image next held addr size borrow
    rw [if_pos ⟨Nat.succ_pos _, width, fits⟩, Option.map_some, Option.bind_some]
    exact current.finishBase handler.control entry handler.links write saved abi
      (offset := 528) (xs := (VM.bigEndian total (flags.toNat%8+1)).reverse)
      (by simp only [VM.bigEndian, List.length_map, List.length_reverse, List.length_range]; omega)
      (by simp only [VM.bigEndian, List.length_map, List.length_reverse, List.length_range]; omega)
      call
  rw [if_neg fits] at out
  rw [if_neg (fun h => fits h.2.2)]
  exact current.failBase handler.control handler.links saved
    (BaseOp.DigitsCharge.reject handler.links.code handler.links.entry.toLayout image out held.toFrame)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
