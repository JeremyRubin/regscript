import ExecPolicyLoad32Write
import WalkExecAllPackRead
import WalkExecAllPackModel
import WalkExecAllPairWrite
import WalkExecAllOrdinarySteps

/-! PACK and PACKCOMPACT finish with the same output slot and
  receipt. A rejected conversion may already have filled the slot. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor : Nat}
  {b format sel : UInt8} {work : Work} {calls : UInt32} {args rest xs out : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {byte : Nat}

theorem BaseHandler.finishPack
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (write : StepWriter e lengths storage writer)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args ++ rest)
      st s a h work calls cursor w)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (sp : t 2+112 = e.v 2) (machine : t 10 = e.v 10) (dst : t 13 = b.toNat%16)
    (read : ReadStep e.v m a)
    (ready : WriteState e lengths storage k (pos+1+args.length) rest
      (dispatchState st) m (Batch.unitCost work) (calls+1) cursor)
    (small : out.length ≤ 9)
    (result : ∃ z, (∀ i, i < PolicyOp.base t+576 ∨ PolicyOp.base t+585 ≤ i → z i = m i) ∧
      if xs.length ≠ 8 ∨ (Batch.unitCost work).remaining.toNat < packFee out.length then
        PolicyOp.Answer e.text e.domain s t (e.start+595) z false
      else
        let r := receipt t z (bodyCost (Batch.unitCost work) (packFee out.length))
        ∃ n u, PolicyOp.Active e.domain t u (e.start+595) r ∧
          u 12 = PolicyOp.base t+576 ∧ u 13 = out.length ∧
          SourceOp.Borrow e.domain r (PolicyOp.base t+576) out ∧
          Link.AtPC e.text e.domain s n (policy+756) u r) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (if xs.length ≠ 8 then none else packWrite (dispatchState st) b out out.length)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  obtain ⟨z, same, result⟩ := result
  have entry := handler.ctrl.entry
  have top : PolicyOp.base t+640 = t 2 := by
    have := handler.space.room
    unfold PolicyOp.base
    omega
  have spill : WalkSpills e.v z m := fun i live => same i (by omega)
  have temp : ReadStep e.v z m := fun i area _ _ => same i (by omega)
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  split at result
  · rename_i invalid
    have status := localPolicyStatus caller handler.control.effect unary spill result
    have finish := handler.control.finish
    have failed := status.failed finish.status finish.image (by decide) (by decide)
    rw [show (if xs.length ≠ 8 then none else packWrite (dispatchState st) b out out.length)
        = none by unfold packWrite; split; rfl; rw [if_pos (by omega)]]
    exact Link.ThroughMemory.done (paid.before.reject
      ⟨z, (temp.trans read).range, failed.free finish.status finish.exit finish.image⟩)
  rename_i valid
  rw [if_neg (by omega), packWrite, if_neg (by omega)]
  obtain ⟨_, u, live, ptr, len, value, next⟩ := result
  have scratch := ready.scratch entry handler.space handler.arena handler.origin
    (z := z) (fun i area => same i (by omega))
  obtain ⟨kept, changes, state⟩ := policyMeter
    (next := bodyCost (Batch.unitCost work) (packFee out.length)) entry
    machine spill (temp.trans read) scratch.state
  have charged := paid.writeState (args := args) (rest := rest) (cost := packFee out.length)
    entry handler.space handler.arena (by omega) changes state
  obtain ⟨v, arg, hit⟩ := handler.move.move.handler.transfer handler.move.image next
    live.toFrame live.machine live.dest ptr len value
  have fits := PolicyOp.Size.AtWord.fits hit live.stack.fits (fun i other =>
    arg.fixed i (by simp [volatile]; omega) (by omega) (by simp [PolicyOp.slots]; omega))
  have abi : WriteCall e s v _ writer (policy+760) (b.toNat%16) (PolicyOp.base t+576) out :=
    ⟨fits, arg.link, arg.machine.trans machine, arg.dest.trans dst,
      arg.ptr, arg.len, arg.value, _, hit⟩
  have := arg.sp
  apply WriteOutcome.finish (write (b := b) charged abi (by omega)
    (fun _ => .inl (by omega)) (by omega)) handler.control entry
  intro back mem status response spills low
  obtain ⟨_, _, preserved, answer, returned⟩ := response
  apply localPolicyStatus (caller.keep kept) handler.control.effect unary spills
  exact handler.move.move.handler.finish handler.move.move.entry.toLayout handler.move.image returned
    (arg.toFrame.keep preserved (fun i lo hi => low i (by omega) (by omega))) answer

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
