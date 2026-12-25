import WalkExecAllCurveRead
import WalkExecAllReadMemory
import WalkExecAllServiceView

/-! A successful LOADCURVE advances its reader, optionally replaces the
  fee counters, and installs a 24-byte curve record. Only the last store
  changes the service view. Neither step can move the witness cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st old : State} {s back : Cpu} {w t : Registers}
  {a z m src h r : RAM} {lengths storage slots pos cursor cost : Nat} {b : UInt8}
  {work : Work} {calls : UInt32} {args rest : Bytes} {site : BatchId.Site} {sites : BaseSites}
  {policy take reader writer cell : Nat} {svc : Link.Services} {d : VM.Domain}

private theorem installCurve
    (ready : WriteState e lengths storage k pos rest st h work calls cursor)
    (view : ServiceView e svc old h)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (same : ∀ i, i < e.v 10+328 ∨ e.v 10+352 ≤ i → r i = h i)
    (curve : Link.Curve e.domain r (e.v 10+328) d) (safe : DescriptorSafe e r) :
    WriteState e lengths storage k pos rest {st with curve := d} r work calls cursor ∧
    ServiceView e svc {st with curve := d} r := by
  have position : readLE r 8 (e.v 10+56) = cursor :=
    (read_same _ _ (fun i lo hi => same i (by omega))).trans ready.stream.position
  obtain ⟨table, ptr, slots⟩ := view.table
  refine ⟨ready.update entry arena (fun i away => same i away.2) position ready.remaining ⟨curve, safe⟩,
    ⟨table, (read_same _ _ (fun i lo hi => same i (by omega))).trans ptr,
      slots.current ?_⟩, curve, safe⟩
  intro i byte _
  have := byte.machine
  exact same i (by omega)

private theorem curveReads
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (call : EffectCall e.v t e.start 35) (held : PolicyRead e.v m z)
    (scratch : PolicyOp.Pair.Scratch t src m)
    (debit : h = src ∨ ∃ next, h = receipt t src next) :
    ReadStep e.v h z ∧ WalkSpills e.v h m := by
  have input := pairScratch call.sp call.reader scratch
  have same (i : Nat) (away : i < e.v 10+16 ∨ e.v 10+24 ≤ i) : h i = src i := by
    rcases debit with rfl | ⟨next, rfl⟩
    · rfl
    exact receipt_outside _ _ _ _ (by rw [call.machine]; exact away)
  have := entry.top
  have := entry.machine
  have := entry.high
  exact ⟨fun i area pos fee => (same i (by omega)).trans
    ((input i (by omega) pos).trans (held i (by omega) pos)),
    fun i live => (same i (by omega)).trans (input.spills i live)⟩

theorem BaseHandler.curveReject
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (call : EffectCall e.v t e.start 35) (held : PolicyRead e.v m z)
    (scratch : PolicyOp.Pair.Scratch t src m)
    (debit : h = src ∨ ∃ next, h = receipt t src next)
    (answer : PolicyOp.Answer e.text e.domain back t (e.start+538) h false) :
    e.result none back := by
  obtain ⟨read, spills⟩ := curveReads handler.ctrl.entry call held scratch debit
  have code := handler.control
  have status := caller.verifyStatus code.effect spills answer
  have failed := (status.failed code.finish.status code.finish.image (by decide) (by decide)).free
    code.finish.status code.finish.exit code.finish.image
  exact ⟨h, failed, paid.before.kept.store (read.range.trans paid.writes.control.range).store,
    by simp⟩

theorem BaseHandler.curveFinish
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (args ++ rest) st s a z work calls cursor w)
    (view : ServiceView e svc st a)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (call : EffectCall e.v t e.start 35) (held : PolicyRead e.v m z)
    (enough : cost ≤ (dispatchState st).remaining)
    (answer : PolicyOp.Answer e.text e.domain back t (e.start+538) r true)
    (current : readLE h 8 (t 11+16) = pos+1+(args++rest).length-rest.length)
    (scratch : PolicyOp.Pair.Scratch t src m)
    (charge : h = src ∧ cost = 0 ∨ h = receipt t src (bodyCost (Batch.unitCost work) cost))
    (outside : ∀ i, i < t 10+328 ∨ t 10+352 ≤ i → r i = h i)
    (curve : Link.Curve e.domain r (t 10+328) d) (safe : DescriptorSafe e r) :
    e.live (fun k pos wire st a => invariant e (Cells e lengths storage) k pos wire st a ∧
      ServiceView e svc st a) k (pos+1+args.length) rest
      {dispatchState st with remaining := (dispatchState st).remaining-cost, curve := d} back := by
  have entry := handler.ctrl.entry
  have code := handler.control
  have start := paid.op.state
  rw [Scope.afterByte paid.before.head] at start
  obtain ⟨read, spills⟩ := curveReads entry call held scratch
    (h := h) (charge.imp And.left fun eq => ⟨_, eq⟩)
  have step : ReadStep e.v h a := fun i area pos fee =>
    (read i area pos fee).trans (paid.writes i (by omega) pos fee)
  have budget : ExecBudget e.v h (bodyCost (Batch.unitCost work) cost) (calls+1) := by
    have localRead := pairScratch call.sp call.reader scratch
    have initial : ExecBudget e.v src (Batch.unitCost work) (calls+1) :=
      start.budget.keep fun i lo _ =>
        (localRead.field entry i lo).trans (held.field entry i lo)
    rcases charge with ⟨rfl, rfl⟩ | rfl
    · simpa [bodyCost] using initial
    exact initial.receipt call.machine _
  have ready := paid.writeState (args := args) (rest := rest) entry
    handler.space handler.arena enough step (readArgs (args := args) start entry handler.origin
      handler.space read budget (by
        rw [call.reader, List.length_append] at current
        rw [show e.v 2+10088+16 = e.v 2+10104 from rfl] at current
        omega))
  rw [call.machine] at outside curve
  obtain ⟨updated, service⟩ := installCurve ready (view.read entry step)
    entry handler.arena outside curve safe
  have := entry.top
  have := entry.machine
  have := entry.high
  have restored : WalkSpills e.v r m := fun i live =>
    (outside i (by omega)).trans (spills i live)
  have status := caller.verifyStatus code.effect restored answer
  have loop := status.more code.driver.status code.driver.image
  have walk := loop.nested code.driver entry updated.state (by simp)
  exact ⟨r, _, _, cursor, ⟨⟨walk, updated.frames⟩, updated.root, updated.bound, updated.head,
    updated.idle, updated.stream, updated.remaining, updated.words, updated.kept, updated.metadata⟩,
    ⟨updated.backed, updated.cells⟩, service⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
