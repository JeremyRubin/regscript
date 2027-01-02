import ExecPolicyVerifyRun
import WalkExecBankView

/-! Resolve a policy operand for the ALU, scalar JOIN or VERIFY. The reader
  advance and spills cannot change the source or the active ordinal. -/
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
  {x : BranchPrefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site} {sel : UInt8} {left right mid stop pos compact source : Nat}
  {yes : Bool} {rest body : List UInt8} {z : RAM}
variable {policy take workspace slots width lengths storage : Nat}
  {st : ReleaseMachine.State} {e : ReleaseControl.Effects ReleaseMachine.State}
  {invoke : ReleaseControl.Invoke ReleaseMachine.State} {dir : ReleaseControl.Directory}
  {definition : Option Nat}
open ReleaseBatch
variable {t u r : Registers} {fuel operand : Nat}
  {banks : List ReleaseMachine.Bank} {file : Register → Bytes}

theorem PolicyRead.range (same : PolicyRead v a m) : RangeWrites v a m :=
  fun k scratch cursor _ _ => same k (by omega) (by omega)

theorem ExecutionState.operandInputsWithin {depth : Nat}
    (state : ExecutionState domain v m (caller 11) program count 0x1bca0 bytes work calls cur fs)
    (entry : DequeCaller domain v caller pc) (data : SourceOp.Data bytes)
    (rom : 0x1bca0+bytes.length ≤ v 2-depth ∨ v 2+22576 ≤ 0x1bca0)
    (writes : ∀ i, (i < v 2-depth ∨ v 2 ≤ i) → (i < v 2+10104 ∨ v 2+10112 ≤ i) → a i = m i)
    (machine : t 10 = v 10)
    (scratch : v 2-depth ≤ t 12 ∧ t 12+16 ≤ v 2) :
    SourceOp.Inputs domain t a (currentOrdinal v m) := by
  have := entry.top
  have := entry.high
  have := entry.machine
  have := state.rom.outside.2
  have := data.size
  have eq (k n : Nat) : readLE a n (t 10+k) = readLE m n (v 10+k) := by
    rw [machine]
    exact read_same _ _ (fun i lo _ => writes i (by omega) (by omega))
  refine ⟨fun k lo hi => entry.mapped k (by omega) (by omega), ?_, ?_, ?_,
    data.tables (state.rom.keep ?_).toRodata, by omega, by omega, by omega⟩
  · rw [eq, state.budget.pool]
    unfold poolBase
    omega
  · rw [eq, currentOrdinal]
    split <;> rename_i flag <;> simp [flag]
  · intro i value
    rw [eq]
    unfold currentOrdinal at value
    split at value
    · contradiction
    exact Option.some.inj value
  exact fun k lo hi => writes k (by omega) (by omega)

theorem ExecutionState.operandInputs {depth : Nat}
    (state : ExecutionState domain v m (caller 11) program count 0x1bca0 bytes work calls cur fs)
    (entry : DequeCaller domain v caller pc) (data : SourceOp.Data bytes)
    (rom : 0x1bca0+bytes.length ≤ v 2-depth ∨ v 2+22576 ≤ 0x1bca0)
    (writes : PolicyRead v a m) (machine : t 10 = v 10)
    (scratch : v 2-depth ≤ t 12 ∧ t 12+16 ≤ v 2) (deep : 752 ≤ depth := by decide) :
    SourceOp.Inputs domain t a (currentOrdinal v m) :=
  state.operandInputsWithin entry data rom (fun i block pos => writes i (by omega) pos)
    machine scratch

def OperandReads (text : List Nat) (domain : Nat → Prop) (v : Registers) (m : RAM)
    (file : Register → Bytes) (banks : List ReleaseMachine.Bank) :=
  ∀ {a t s fuel pc source sel ord}, RangeWrites v a m → t 10 = v 10 →
    v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ v 2 →
    SourceOp.Code (loadLinked text 0) source → SourceOp.AccessCode (loadLinked text 0) source →
    Link.Image text → Link.AtPC text domain s fuel source t a → SourceOp.Args t pc sel →
    SourceOp.Inputs domain t a ord →
    SourceOp.Reads text domain s t pc a (SourceOp.value file banks ord sel)

theorem OperandReads.keep (reads : OperandReads text domain v m file banks)
    (writes : RangeWrites v a m) : OperandReads text domain v a file banks :=
  fun more => reads (more.trans writes)

theorem OperandReads.sources (entry : DequeCaller domain v caller pc)
    (arena : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-writerDepth ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+(3080+15*width) < 2^64)
    (regs : CallRegisters v m workspace width file)
    (view : BankView domain v m lengths storage banks) :
    OperandReads text domain v m file banks := by
  intro a t s fuel back source sel ord change machine scratch code access image hit abi input
  exact code.read access image hit abi input entry arena (regs.afterControl arena entry gap change)
    (view change machine scratch) machine (by omega) endPtr

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
