import WalkExecBranchRegister
import WalkExecRangeWrites
import SourceRead

/-! Bank values live outside the scratch, frame, receipt and ordinal
  bytes written by control flow. Require the actual memory view there for
  every choice of the two-word output in scratch. -/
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

def BankView (domain : Nat → Prop) (v : Registers) (m : RAM)
    (lengths storage : Nat) (banks : List ReleaseMachine.Bank) :=
  ∀ {a : RAM} {t : Registers}, RangeWrites v a m → t 10 = v 10 →
    v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ v 2 →
    SourceOp.Banks domain a t (poolBase v) lengths storage banks

theorem BankView.keep (data : BankView domain v m lengths storage banks)
    (same : RangeWrites v a m) : BankView domain v a lengths storage banks :=
  fun later => data (later.trans same)

theorem BankView.branchSource (data : BankView domain v m lengths storage banks)
    (regs : CallRegisters v m workspace width file)
    (code : SourceOp.AccessCode (loadLinked text 0) source)
    (arena : ArenaSpace domain v workspace slots width)
    (entry : DequeCaller domain v caller back) (endPtr : workspace+(4080+15*width) < 2^64)
    (args : TableArgs domain v w) (call : ExecCall v w site owner) :
    Conditional.Resolve text domain w m source ord sel (SourceOp.value file banks ord sel) := by
  intro a t s fuel pc same machine dest common image hit abi input
  have change : ControlWrites v a m := fun i sp cursor _ _ =>
    call.branchRead args same i sp (by omega)
  have := entry.low
  have := args.sp
  change t 12 = w 2-80-80+8 at dest
  have scratch : v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ v 2 := by omega
  have ptr := machine.trans call.machine
  exact common.read code image hit abi input entry arena (regs.control arena entry change)
    (data change.range ptr scratch) ptr (by have := arena.safe.1; omega) endPtr

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
