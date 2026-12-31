import WalkExecBudget

/-! Specialize the caller, meter and pool facts to the registers of
  the first rs_walk_step call after it consumes a packed header. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {calls : UInt32} {b : UInt8} {bs : List UInt8}

theorem ExecBudget.first (budget : ExecBudget v m work calls)
    (entry : DequeCaller domain v caller pc) (space : ArenaSpace domain v workspace slots width)
    (small : count ≤ 255) :
    ExecBudget v (firstRAM v m workspace count storage p n) work calls :=
  budget.keep (fun _ lo hi => firstRAM.machine entry space small lo hi)

theorem ExecBudget.allocate {zero : Bool} {contents : RAM} (budget : ExecBudget v m work calls)
    (fresh : OutsideDeque v storage size) :
    ExecBudget v (allocationRAM m zero storage size contents) work calls := by
  have := fresh.2
  exact budget.keep (fun _ lo hi => allocationRAM.outside (by omega))

theorem ExecBudget.meter (budget : ExecBudget v m work calls)
    (entry : DequeCaller domain v caller pc) (call : ExecCall v w site owner)
    (args : TableArgs domain v w) (abi : Caller domain w (site+216) p n) :
    let a := consumed w n b bs m
    Meter domain w a work calls ∧ readLE a 8 (w 10+344) = poolBase v := by
  have := entry.top
  have := entry.high
  have := entry.room
  have := entry.machine
  have := args.sp
  have := call.reader
  have same : ExecBudget v (consumed w n b bs m) work calls :=
    budget.keep (fun k lo hi => abi.consumedOutside k (by omega) (by omega))
  dsimp only
  refine ⟨⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  all_goals rw [call.machine]
  · omega
  · exact fun k lo hi => entry.mapped k (by omega) (by omega)
  · exact same.balance
  · exact fun k lo hi => entry.mapped k (by omega) (by omega)
  · exact fun k lo hi => entry.mapped k (by omega) (by omega)
  · exact same.spent
  · exact same.dispatched
  exact same.pool

theorem ExecCall.consumedLocal (call : ExecCall v w site owner)
    (args : TableArgs domain v w) (abi : Caller domain w (site+216) p n) :
    LocalWrites v (consumed w n b bs m) m := by
  have := args.sp
  have := call.reader
  exact fun k out => abi.consumedOutside k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
