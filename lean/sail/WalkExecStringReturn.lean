import WalkExecStringTable
import WalkExecVerifyMemory
import WalkExecControlCode

/-! A failed string debit leaves the meter untouched. A writer return
  and an unfunded debit both rejoin the walker's shared outcome test. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {addr start writer site fuel pc owner : Nat}
  {work : Work} {calls : UInt32} {b id : UInt8}
variable {policy count : Nat} {program : List UInt8} {cur : Suspended} {fs : List Suspended}

private theorem WalkCaller.stringStatus (saved : WalkCaller domain v w t caller pc m site owner)
    (exit : ScanExit text start) (kept : Preserved t u)
    (hit : Link.AtPC text domain s fuel (start+437) u m) :
    AtStatus text domain s v caller pc m site owner (stepStatus (u 10)) := by
  have frame := saved.inner.keep (t := u) (a := m) (fun i _ q => kept i q) (fun _ _ _ => rfl)
  obtain ⟨_, _, same, value, out⟩ := exit.packed hit frame
  have held : Restores w _ := fun i _ quiet => same i quiet
  exact ⟨_, _, out, saved.args.restored held out, saved.outer.steady (.ofRestores held),
    saved.call.toExecRegs.after held, value⟩

theorem WalkCaller.stringReturn (saved : WalkCaller domain v w t caller pc m site owner)
    (code : StringCode (loadLinked text 0) start writer) (exit : ScanExit text start)
    (kept : Preserved t u) (hit : Link.AtPC text domain s fuel (start+350) u m) :
    AtStatus text domain s v caller pc m site owner (stepStatus (u 10)) :=
  saved.stringStatus exit kept (hit.then_tail exit.image (by decide) (code.back u))

theorem WalkCaller.stringShort (saved : WalkCaller domain v w t caller pc m site owner)
    (constant : ConstantCode text start policy) (exit : ScanExit text start)
    (finish : ExecFinish text site start) (writes : VisitWrites v m z) {left : Nat}
    (hit : Link.AtPC text domain s fuel (start+63) (stringTest rv t left) m) :
    FailedRange text domain s v caller pc z site owner := by
  obtain ⟨_, _, read⟩ := constant.read
  have next := hit.then_tail exit.image (by decide) (read.code.fail rv _)
  have kept : Preserved t (put (stringTest rv t left) 10 (rv.plus 0 0)) := by
    unfold stringTest
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have status : AtStatus text domain s v caller pc m site owner 0 :=
    saved.stringStatus exit kept next
  exact ⟨m, writes.range, (status.failed finish.status finish.image (by decide)
    (by decide)).free finish.status finish.exit finish.image⟩

theorem ExecutionState.stringReceipt
    (state : ExecutionState domain v m (caller 11) program count addr bytes work calls cur fs)
    (entry : DequeCaller domain v caller pc) (writes : VisitWrites v m z) :
    let a := receipt v m (bodyCost work 4)
    ReadStep v a z ∧ WalkSpills v a m ∧
    ExecutionState domain v a (caller 11) program count addr bytes (bodyCost work 4) calls cur fs := by
  let next := bodyCost work 4
  let a := receipt v m next
  have same : MeterWrites v a m := by
    intro i away
    unfold a receipt
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  have := state.rom.outside.2
  have driver := same.driver entry state.driver state.outside
  refine ⟨fun i sp pos fee => (same i fee).trans (writes i (by omega) pos),
    same.spills entry, driver, ?_, state.rom.keep (fun i lo hi => same i (by omega)), state.outside⟩
  refine ⟨?_, read_store _ _ _ _ next.remaining.toNat_lt, ?_, driver.data.pool⟩
  · unfold receipt
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ next.spent.toNat_lt
  exact (read_same _ _ (fun i lo hi => by
    unfold receipt
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)])).trans
      state.budget.dispatched

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
