import WalkExecEndWrites
import WalkTruthResident

/-! Supply rs_source from the execution machine, including the
  current ordinal only when its activation byte is set. The
  selector and length reads may already have changed scratch. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}

def currentOrdinal (v : Registers) (m : RAM) :=
  if readLE m 1 (v 10+73) = 0 then none else some (readLE m 1 (v 10+72))

theorem ExecCall.branchRead (call : ExecCall v w site owner)
    (args : TableArgs domain v w) (same : Outside w a m) :
    VisitWrites v a m := by
  have := args.sp
  have := call.reader
  exact fun k sp cursor => same k (by omega) (by omega)

theorem ExecCall.branchWrites (call : ExecCall v w site owner)
    (args : TableArgs domain v w) (same : Outside w a m) (small : n < 36) :
    let out := Conditional.branchState w n len mid stop yes a
    ∀ k, (k < v 2-256 ∨ v 2 ≤ k) → (k < v 2+10096 ∨ v 2+10556 ≤ k) → out k = m k := by
  have := args.sp
  have := call.reader
  intro out k sp fields
  exact (Conditional.branchState.keep small (by omega)).trans (same k (by omega) (by omega))

theorem Instruction.environment
    (step : Instruction text domain s v w caller pc m site start owner program count 0x1b078 bytes
      work calls cur fs 0x53 (sel::bs))
    (entry : DequeCaller domain v caller pc) (data : SourceOp.Data bytes) :
    Conditional.Environment domain w m (currentOrdinal v m) := by
  have := step.args.sp
  have := step.call.reader
  have := step.call.machine
  have := entry.top
  have := entry.high
  have := entry.low
  have := entry.room
  have := entry.machine
  have := step.state.rom.outside.2
  have := step.state.rom.outside.1
  have := data.size
  refine ⟨by omega, ?_⟩
  intro a same t machine output
  change t 12 = w 2-80-80+8 at output
  have eq (k n : Nat) (bound : k+n ≤ 360) :
      readLE a n (t 10+k) = readLE m n (v 10+k) := by
    rw [machine, step.call.machine]
    exact read_same _ _ (fun i lo hi => same i (by omega) (by omega))
  refine ⟨fun k lo hi => entry.mapped k (by omega) (by omega), ?_, ?_, ?_,
    data.tables (step.state.rom.keep ?_).toRodata, by omega, by omega, by omega⟩
  · rw [eq _ _ (by decide), step.state.budget.pool]
    unfold poolBase
    omega
  · rw [eq _ _ (by decide), currentOrdinal]
    split <;> rename_i flag <;> simp [flag]
  · intro i value
    rw [eq _ _ (by decide)]
    unfold currentOrdinal at value
    split at value
    · contradiction
    exact Option.some.inj value
  exact fun k lo hi => same k (by omega) (by omega)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
