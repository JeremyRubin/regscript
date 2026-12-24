import WalkExecBankSetup
import WalkExecArgMain

/-! Lift a successful allocator return through installation of
  the arena. The array flag forces the zeroing allocator. A null
  return remains on the separate allocation-failure path. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

variable {domain : Nat → Prop} {v t caller : Registers} {m a : RAM}
  {pc id storage size used lengths out workspace slots width cost : Nat}
  {b : ReleaseDirectory.Bank} {banks : List ReleaseDirectory.Bank}
  {bank : ReleaseMachine.Bank} {dir : ReleaseControl.Directory} {program : List UInt8}

open SourceOp ReleaseInterpreter
variable {p n count site start addr owner : Nat} {s : Cpu}
  {text bytes : List Nat} {contents : RAM} {zero : Bool} {calls : UInt32}
  {work : CSource.Charge.Work}

structure FreshSources (domain : Nat → Prop) (v : Registers) (storage : Nat)
    (dir : ReleaseControl.Directory) (origin n addr len workspace slots width : Nat) : Prop where
  fresh : FreshRegisters v storage (storageBytes dir) origin n addr len workspace slots width
  bound : storage+storageBytes dir < 2^64
  mapped : Mapped domain (storageBytes dir) storage
  stack : storage+storageBytes dir ≤ v 2-execStackDepth ∨ v 2+22576 ≤ storage

theorem FreshSources.room {origin len : Nat}
    (fresh : FreshSources domain v storage dir origin n addr len workspace slots width) :
    storage+storageBytes dir ≤ 2^64 :=
  Nat.le_of_lt fresh.bound

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
