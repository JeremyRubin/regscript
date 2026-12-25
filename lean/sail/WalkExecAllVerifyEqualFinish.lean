import WalkExecAllBaseCharge
import WalkExecAllDigitsFinish
import ExecVerifyEqualCompare

/-! VERIFY_EQUAL returns through the base status test. A short budget
  rejects before the receipt. A mismatch rejects after the debit,
  and equality resumes the walker with all cells unchanged. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor p q fuel : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {args rest xs ys : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

theorem BaseHandler.compareEqual
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (compare : BaseOp.EqualCompare (loadLinked e.text 0) sites.base)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (ready : WriteState e lengths storage k (pos+1+args.length) rest (dispatchState st) m
      (Batch.unitCost work) (calls+1) cursor)
    (read : ReadStep e.v m a)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (abi : BaseArgs e.v t e.start b)
    (mapped : Mapped e.domain 1648 (BaseOp.base t))
    (hit : Link.AtPC e.text e.domain s fuel (sites.base+465) u m)
    (active : BaseOp.EqualActive e.domain t u (e.start+356) m)
    (first : readLE m 8 (BaseOp.base t+536) = p) (left : readLE m 8 (BaseOp.base t+544) = xs.length)
    (second : readLE m 8 (BaseOp.base t+16) = q) (right : readLE m 8 (BaseOp.base t+24) = ys.length)
    (x : SourceOp.Borrow e.domain m p xs) (y : SourceOp.Borrow e.domain m q ys)
    (cx : SourceOp.MeterClear (t 10) p xs.length) (cy : SourceOp.MeterClear (t 10) q ys.length)
    (limit : max xs.length ys.length ≤ 520) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (let cost := VM.units (max xs.length ys.length)
       if (dispatchState st).remaining < cost ∨ xs ≠ ys then none
       else some {dispatchState st with remaining := (dispatchState st).remaining-cost})
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+args.length) rest) := by
  have result := compare.run handler.links.code handler.links.entry.toLayout handler.move.image
    hit active mapped (handler.machine abi ready.state.budget) first left second right x y cx cy limit
  have balance := dispatchState.balance paid.before.balance.symm paid.funded
  dsimp only at result ⊢
  rw [← balance] at result
  let cost := VM.units (max xs.length ys.length)
  by_cases short : (dispatchState st).remaining < cost
  · rw [if_pos short] at result
    rw [if_pos (.inl short)]
    exact ready.failBase handler.control handler.links caller result
  rw [if_neg short] at result
  obtain ⟨current, saved⟩ := handler.charge paid ready read caller abi
    (Nat.le_of_not_gt short) (fun _ _ => rfl)
  apply Link.ThroughMemory.bind result
  intro back answer
  by_cases equal : xs = ys
  · rw [if_neg (not_or.mpr ⟨short, fun ne => ne equal⟩)]
    rw [show (xs == ys) = true by simp [equal]] at answer
    have status := baseStatus handler.links saved answer
    have driver := handler.control.driver
    have loop := status.more driver.status driver.image
    have walk := loop.nested driver handler.ctrl.entry current.state (by simp)
    exact Link.ThroughMemory.done ⟨_, _, _, cursor,
      ⟨⟨walk, current.frames⟩, current.root, current.bound, current.head, current.idle,
        current.stream, current.remaining, current.words, current.kept, current.metadata⟩,
      current.backed, current.cells⟩
  rw [if_pos (.inr equal)]
  rw [beq_eq_false_iff_ne.mpr equal] at answer
  exact current.failBase handler.control handler.links saved answer

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
