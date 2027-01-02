import WalkExecAllBaseSource
import WalkExecAllDigitsFinish
import WalkExecAllJoinBitsModel
import ExecJoinBitsShift
import ExecWriteUint

/-! JOIN_BITS passes the combined word to write_uint. Only the
  serializer's 16-byte frame can change before the value writer.
  The base caller resumes after both nested returns. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {m : RAM} {lengths storage slots pos cursor n width fuel : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {rest : Bytes}
  {policy uint writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.writeJoinBits
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (shiftCode : BaseOp.JoinBitsShift (loadLinked e.text 0) sites.base uint)
    (store : Uint.Code (loadLinked e.text 0) uint writer)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (hit : Link.AtPC e.text e.domain s fuel uint u m)
    (active : BaseOp.Writer e.domain t u (e.start+273) m)
    (fits : ∀ i, u i < 2^64) (link : u 1 = address (sites.base+546))
    (machine : u 10 = t 10) (dst : u 11 = t 13)
    (value : u 12 = n) (size : u 13 = width) (big : u 14 = 0) (small : 1 ≤ width ∧ width ≤ 8) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      ((uintOutput n width).bind (writeValue st b))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have layout := handler.links.entry.toLayout
  have := active.stack.top
  have := active.sp
  have := abi.sp
  have := handler.space.room
  have mapped : Mapped e.domain 16 (u 2-16) :=
    fun i lo hi => entry.stack i (by omega) (by omega)
  have result := store.run image hit fits link mapped (by omega) value size big small
  have prepared {a : RAM} (same : ∀ i, i < u 2-16 ∨ u 2 ≤ i → a i = m i) :
      WriteState e lengths storage k pos rest st a work calls cursor ∧
        WalkCaller e.domain e.v w t e.caller e.pc a e.site e.owner :=
    ⟨ready.scratch entry handler.space handler.arena handler.origin (fun i away => same i (by omega)),
      caller.keep (fun i live => same i (by omega))⟩
  unfold uintOutput
  simp only [small.1, small.2, true_and]
  split
  · rename_i valid
    rw [if_pos valid] at result
    obtain ⟨a, v, same, call⟩ := result
    obtain ⟨current, saved⟩ := prepared same
    have := call.sp
    have len : (VM.bigEndian n width).length = width := by simp [VM.bigEndian]
    have invoke : WriteCall e s v a writer (uint+26) (b.toNat%16) (u 2-16) (VM.bigEndian n width) :=
      ⟨call.fits, call.link, call.arg.trans (machine.trans abi.machine),
        call.dst.trans (dst.trans abi.dst), call.ptr, call.len, call.value, call.hit⟩
    have source : WriterSource e v (u 2-16) (VM.bigEndian n width) := fun _ => .inl (by omega)
    apply WriteOutcome.finish (write current invoke (by omega) source (by omega)) handler.control entry
    intro back r ok returned spills kept
    have answer := store.finish image call returned (fun i lo hi => kept i lo (by omega))
    exact baseStatus handler.links (saved.keep spills) (shiftCode.finish layout image active answer
      (fun i lo hi => (kept i (by omega) (by omega)).trans (same i (.inr lo))))
  rename_i invalid
  rw [if_neg invalid] at result
  obtain ⟨_, same, answer⟩ := result
  obtain ⟨current, saved⟩ := prepared same
  exact current.failBase handler.control handler.links saved
    (shiftCode.finish layout image active answer (fun i lo _ => same i (.inr lo)))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
