import WalkExecSelections
import WalkExecBankView

/-! Concrete register and bank views supply the exact source
  outcomes after any number of charged control and reserved steps. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
open ReleaseBatch
variable {caller : Registers} {back slots : Nat} {file : Register → Bytes} {flag : Bool}
variable {ord : Option Nat} {st : ReleaseMachine.State} {banks : List ReleaseMachine.Bank}
  {lengths storage : Nat}
variable {site owner : Nat}
variable {actual : Option Nat} {yes : Bool} {z : RAM} {answers : UInt8 → Option Nat → Option Bool}

def ExactReads (text : List Nat) (domain : Nat → Prop) (v : Registers) (m : RAM)
    (file : Register → Bytes) (banks : List ReleaseMachine.Bank) :=
  ∀ {a w site owner source sel ord}, RangeWrites v a m →
    TableArgs domain v w → ExecCall v w site owner → SourceOp.AccessCode (loadLinked text 0) source →
    ∃ value, Conditional.Resolve text domain w a source ord sel value ∧
      value.bind (ReleaseControl.branchTruth sel) = testSource file banks sel ord

theorem ExactReads.keep (reads : ExactReads text domain v m file banks) (same : RangeWrites v a m) :
    ExactReads text domain v a file banks :=
  fun later => reads (later.trans same)

theorem ExactReads.defined (reads : ExactReads text domain v m file banks) :
    RangeReads text domain v m (testSource file banks) := by
  intro a w site owner source sel ord actual yes change args call access selected matchOrd
  obtain ⟨value, resolve, eq⟩ := reads (sel := sel) (ord := actual) change args call access
  exact ⟨value, resolve, eq.trans (sourceOrdinal selected matchOrd)⟩

theorem ExactReads.sources
    (entry : DequeCaller domain v caller back) (space : ArenaSpace domain v workspace slots width)
    (gap : workspace+workspaceSize slots width ≤ v 2-704 ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+(4080+15*width) < 2^64)
    (regs : CallRegisters v m workspace width file)
    (view : BankView domain v m lengths storage banks) :
    ExactReads text domain v m file banks := by
  intro a w site owner source sel ord change args call access
  have current := regs.afterControl space entry gap change
  exact ⟨_, BankView.branchSource (view.keep change) current access space entry endPtr args call,
    rfl⟩

def initialTest (dir : ReleaseControl.Directory) :=
  testSource (fun _ => []) (ReleaseInterpreter.initialBanks dir.banks)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
