import WalkExecFlow

/-! Replay an exact register and budget result. A failed path returns
  none even if it exhausts its budget before the failing instruction. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch

variable {file : Register → Bytes} {banks : List ReleaseMachine.Bank}
  {st : ReleaseMachine.State} {out : Option FlowResult} {cost ticks : Nat}

structure FlowReplayState (banks : List ReleaseMachine.Bank) (file : Register → Bytes)
    (st : ReleaseMachine.State) : Prop where
  clean : st.code = []
  regs : st.registers = file
  bank : st.banks = banks

theorem FlowReplayState.exactReads (data : FlowReplayState banks file st) :
    ExactState (Tests.sources file banks) st :=
  ⟨data.clean, by rw [data.regs, data.bank]⟩

theorem FlowReplayState.write (data : FlowReplayState banks file st) (next : Register → Bytes) :
    FlowReplayState banks next {st with registers := next} :=
  ⟨data.clean, rfl, data.bank⟩

def flowCost (out : Option FlowResult) (st : ReleaseMachine.State) : Option ReleaseMachine.State :=
  out.bind fun r => meteredCost r.cost r.ticks {st with registers := r.file}

theorem flowCharge.plus (cost ticks rest more : Nat) (out : Option FlowResult) :
    flowCharge (cost+rest) (ticks+more) out =
      flowCharge cost ticks (flowCharge rest more out) := by
  cases out <;> simp [flowCharge, Nat.add_assoc]

theorem FlowReplayState.bind (data : FlowReplayState banks file st)
    {run : ReleaseMachine.State → Option ReleaseMachine.State}
    (later : ∀ u, FlowReplayState banks file u → run u = flowCost out u) :
    (meteredCost cost ticks st).bind run = flowCost (flowCharge cost ticks out) st := by
  rw [meteredCost]
  split
  · rename_i funded
    rw [Option.bind_some, later {st with
      remaining := st.remaining-cost, dispatched := st.dispatched+ticks} ⟨data.clean, data.regs, data.bank⟩]
    cases out with
    | none => rfl
    | some result =>
      simp [flowCharge, flowCost, meteredCost, Nat.add_assoc, Nat.sub_sub,
        show result.cost ≤ st.remaining-cost ↔ cost+result.cost ≤ st.remaining by omega]
  cases out with
  | none => rfl
  | some result =>
    simp [flowCharge, flowCost, meteredCost, show ¬cost+result.cost ≤ st.remaining by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
