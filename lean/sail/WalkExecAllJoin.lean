import ExecJoin
import WalkExecAllBaseSource
import WalkExecStringReturn

/-! JOIN starts from the state after the selectors have run, including
  any stack pops. Concatenation debits the resulting budget and writes
  through the same register or deque paths as other base operations. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a m h : RAM} {lengths storage slots pos cursor cost : Nat}
  {b tag : UInt8} {ext start : Nat} {work : Work} {calls : UInt32} {rest : Bytes} {parts : List Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

theorem joinStatus {ok : Bool}
    (exit : ScanExit e.text e.start)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (answer : PolicyOp.Answer e.text e.domain s t (e.start+144) m ok) :
    AtStatus e.text e.domain s e.v e.caller e.pc m e.site e.owner (stepStatus ok.toNat) := by
  obtain ⟨_, _, kept, status, done⟩ := answer
  rw [← status]
  exact caller.packedStatus exit kept done

include handler

theorem BaseHandler.extensionCharged
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (enough : cost ≤ st.remaining)
    (top : ExtensionOp.base t+3904 = t 2)
    (same : ExtensionOp.Join.Outside t h (receipt t m (bodyCost work cost))) :
    WriteState e lengths storage k pos rest {st with remaining := st.remaining-cost}
      h (bodyCost work cost) calls cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner := by
  have entry := handler.ctrl.entry
  have := caller.inner.top.trans caller.args.sp
  have := entry.top
  have := entry.high
  have := entry.machine
  unfold ExtensionOp.Join.Outside at same
  unfold ExtensionOp.base at same top
  have debit : MeterWrites e.v (receipt t m (bodyCost work cost)) m :=
    fun i away => receipt_outside _ _ _ _ (by omega)
  have read : ReadStep e.v h m := fun i area _ outside =>
    (same i (by omega)).trans (debit i outside)
  have budget := (ready.state.budget.receipt machine (bodyCost work cost)).keep
    (a := h) (fun i lo _ => same i (by omega))
  have balance := ready.words.remaining.symm.trans ready.state.budget.balance
  have words := ready.words.charged (ticks := 0) ready.bound balance enough ready.state.budget
    (by simpa using budget) (read.range.hash entry)
  refine ⟨⟨?_, ready.frames.read entry read rfl, ready.root, ready.head,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining,
    Nat.le_trans (Nat.sub_le _ _) ready.bound, words, ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) ready.cells read.range enough⟩,
    (caller.keep (debit.spills entry)).keep (fun i live => same i (by omega))⟩
  apply readArgs (args := []) ready.state entry handler.origin handler.space read budget
  exact (read_same _ _ fun i lo hi =>
    (same i (by omega)).trans (debit.stack entry i (by omega))).trans
    ready.state.driver.current.position

theorem BaseHandler.extensionVerifyMachine
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (budget : ExecBudget e.v m work calls) :
    PolicyOp.VerifyMachine e.domain t m work := by
  have entry := handler.ctrl.entry
  have := caller.inner.top.trans caller.args.sp
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  refine ⟨by omega, by omega, fun i lo hi => entry.mapped i (by omega) (by omega),
    ?_, by rw [machine]; exact budget.spent, by rw [machine]; exact budget.balance⟩
  rw [machine, budget.pool]
  unfold poolBase
  omega

theorem BaseHandler.joinFinish
    (code : ExtensionOp.Join.Code (loadLinked e.text 0) ext)
    (target : ExtensionOp.Join.Calls (loadLinked e.text 0) ext sites.byte start writer)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (write : StepWriter e lengths storage writer)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10) (dst : t 13 = b.toNat%16)
    (call : ExtensionOp.Join.Caller e.domain t u (e.start+144) a)
    (result : Batch.CallResult e.text e.domain s u (ext+104) m true)
    (same : ∀ i, ExtensionOp.base t+3800 ≤ i → i < t 2 → m i = a i)
    (read : readLE m 1 (ExtensionOp.base t+17) = tag.toNat)
    (resolved : ExtensionOp.Join.Parts e.domain t m parts) :
    let xs := ExtensionOp.Join.combine tag parts
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (pricedWrite st b xs (VM.units xs.length))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  intro xs
  have run := code.run layout target handler.move.image call result same read
    (handler.extensionVerifyMachine caller machine ready.state.budget) resolved
  have balance := ready.state.budget.balance.symm.trans ready.words.remaining
  rw [balance] at run
  unfold pricedWrite
  by_cases valid : xs.length ≤ 520 ∧ VM.units xs.length ≤ st.remaining
  · rw [if_pos valid.1, if_pos valid.2]
    rw [if_neg (show ¬(520 < xs.length ∨ st.remaining < VM.units xs.length) by omega)] at run
    apply Link.ThroughMemory.bind run
    rintro back ⟨y, z, outside, invoke⟩
    obtain ⟨current, saved⟩ := handler.extensionCharged ready caller machine valid.2 call.stack.top outside
    have := caller.inner.top.trans caller.args.sp
    have := call.stack.top
    have := invoke.sp
    have dest : WriteCall e back y z writer (ext+428) (b.toNat%16) (ExtensionOp.base t+192) xs :=
      ⟨invoke.fits, invoke.link, invoke.arg.trans machine, invoke.dst.trans dst,
        invoke.ptr, invoke.len, invoke.value, invoke.hit⟩
    have source : WriterSource e y (ExtensionOp.base t+192) xs := fun _ => .inl (by omega)
    apply WriteOutcome.finish (write current dest (by omega) source valid.1) handler.control
      handler.ctrl.entry
    intro last r ok returned spills kept
    exact joinStatus handler.links.exit (saved.keep spills)
      (invoke.finish target layout handler.move.image returned (fun i lo hi => kept i lo (by omega)))
  rw [if_pos (show 520 < xs.length ∨ st.remaining < VM.units xs.length by omega)] at run
  have status := joinStatus handler.links.exit caller run
  have finish := handler.control.finish
  have failed := status.failed finish.status finish.image (by decide) (by decide)
  have rejected : e.result none s := ⟨m, failed.free finish.status finish.exit finish.image,
    ready.kept, by simp⟩
  split
  · rename_i fits
    rw [if_neg (fun funded => valid ⟨fits, funded⟩)]
    exact Link.ThroughMemory.done rejected
  exact Link.ThroughMemory.done rejected

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
