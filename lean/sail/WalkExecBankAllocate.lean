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
  room : storage+storageBytes dir ≤ 2^64
  arrays : arrayFlag dir = true →
    storage+storageBytes dir < 2^64 ∧ Mapped domain (storageBytes dir) storage ∧
      (storage+storageBytes dir ≤ v 2-768 ∨ v 2+22576 ≤ storage)

theorem firstRAM.allocatedBanks {origin len : Nat}
    (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (plan : backing dir slots width = .allocate zero) (live : storage ≠ 0)
    (fresh : FreshSources domain v storage dir origin program.length addr len workspace slots width)
    (pool : readLE (firstRAM v
      (allocationRAM (clearLengths m workspace) zero storage (storageBytes dir) contents)
      workspace count storage p n) 8 (v 10+352) = poolBase v) :
    BankView domain v (firstRAM v
      (allocationRAM (clearLengths m workspace) zero storage (storageBytes dir) contents)
      workspace count storage p n) (readLE m 8 (v 2+9744)) storage (initialBanks dir.banks) := by
  have outside := fresh.fresh.1.program.1
  have stack := outside.1
  intro z t writes machine scratch
  refine firstRAM.bankView data entry space parsed small ?_ outside fresh.room ?_ pool
    writes machine scratch
  · intro k lo hi
    exact (allocationRAM.outside (by omega)).trans (clearLengths.stack space k (by omega) (by omega))
  intro flag
  rw [backing, if_pos flag] at plan
  cases plan
  obtain ⟨bound, mapped, gap⟩ := fresh.arrays flag
  exact ⟨⟨bound, mapped, fun _ lo hi => allocationRAM.zeroed live lo hi⟩, fresh.fresh.2, by omega⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
