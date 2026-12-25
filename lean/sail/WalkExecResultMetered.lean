import WalkExecMeteredMain
import WalkExecResultWords

/-! Combine the directory and execution charges. The two hash counters
  remain at their entry values on the metered control and VERIFY fragment. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {site pc owner : Nat} {work : Work}
  {st : ReleaseMachine.State} {answer : Option ReleaseMachine.State}
variable {dir : ReleaseControl.Directory} {stream : List UInt8}
  {fee cost ticks : Nat}

theorem addCounter.zero (m : RAM) (ptr : Nat) :
    addCounter m ptr 0 = readLE m 4 ptr := by
  change ((readLE m 4 ptr).toUInt32+0).toNat = _
  rw [UInt32.add_zero, UInt32.toNat_ofNat_of_lt' (read_fits m 4 ptr)]

theorem ResultWords.metered
    (enough : fee ≤ work.remaining.toNat)
    (funded : cost ≤ (bodyCost work fee).remaining.toNat)
    (budget : ExecBudget v a (bodyCost (bodyCost work fee) cost)
      ((readLE m 4 (v 10+24)).toUInt32+ticks.toUInt32))
    (hash : ∀ k, v 10+28 ≤ k → k < v 10+36 → a k = m k) :
    ResultWords v m work (meteredState dir stream work fee cost ticks) a := by
  rw [bodyCost.add] at budget
  rw [bodyCost.remaining enough] at funded
  have total : fee+cost ≤ work.remaining.toNat := by omega
  have same (n : Nat) (lo : 28 ≤ n) (hi : n ≤ 32) :
      readLE a 4 (v 10+n) = addCounter m (v 10+n) 0 := by
    rw [addCounter.zero]
    exact read_same _ _ (fun k x y => hash k (by omega) (by omega))
  refine ⟨?_, ?_, budget.dispatched, same 28 (by decide) (by decide),
    same 32 (by decide) (by decide)⟩
  · change _ = (work.spent+(work.remaining.toNat-(work.remaining.toNat-fee-cost)).toUInt32).toNat
    rw [show work.remaining.toNat-(work.remaining.toNat-fee-cost) = fee+cost by omega]
    exact budget.spent
  change _ = work.remaining.toNat-fee-cost
  rw [budget.balance, bodyCost.remaining total, Nat.sub_sub]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
