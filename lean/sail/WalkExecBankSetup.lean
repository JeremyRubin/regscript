import WalkExecBankInitial
import WalkExecLaunch
import WalkExecStoreWrites

/-! Installing cursors and the first reader preserves descriptor
  rows and freshly zeroed array contents. Reused storage has no arrays. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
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

def MoveBanks (domain : Nat → Prop) (v : Registers) (a : RAM)
    (workspace width lengths storage : Nat) (banks : List ReleaseMachine.Bank) :=
  ∀ {m : RAM}, StoreWrites v workspace width m a →
    BankView domain v m lengths storage banks

theorem firstRAM.moveBanks (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (same : ∀ k, v 2+8184 ≤ k → k < v 2+9752 → a k = m k)
    (outside : OutsideDeque v storage (storageBytes dir))
    (room : storage+storageBytes dir ≤ 2^64)
    (zeroed : arrayFlag dir = true → Cleared domain a storage (storageBytes dir) ∧
      AwayFromWorkspace workspace slots width storage (storageBytes dir) ∧
      (storage+storageBytes dir ≤ v 2-execStackDepth ∨ v 2+22576 ≤ storage))
    (pool : readLE (firstRAM v a workspace count storage p n) 8 (v 10+344) = poolBase v) :
    MoveBanks domain v (firstRAM v a workspace count storage p n)
      workspace width (readLE m 8 (v 2+9744)) storage (initialBanks dir.banks) := by
  have := entry.top
  have := entry.machine
  have := entry.high
  obtain ⟨stack, machine⟩ := space.safe
  unfold workspaceSize at stack machine
  have := storageBytes.positive parsed
  have ptr := firstRAM.pointers (m := a) (p := p) (n := n) space small
    (show storage < 2^64 by omega)
  intro z writes
  have kept (k : Nat) (lo : v 2+8184 ≤ k) (hi : k < v 2+9776) :
      z k = firstRAM v a workspace count storage p n k :=
    writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  intro _ _ changed ptrEq lower
  refine data.initial entry parsed ?_ ?_ ?_ outside room ?_ changed ptrEq lower
  · intro k lo hi
    rw [kept k lo (by omega), firstRAM, execRAM.keep (by omega) (by omega),
      storageRAM.keep (by omega) (by omega) (by omega), same k lo hi]
  · exact (read_same _ _ fun k lo hi =>
      writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans pool
  · exact (read_same 8 (v 2+9768) fun k lo hi => kept k (by omega) (by omega)).trans ptr.arena
  intro flag
  obtain ⟨⟨bound, mapped, clear⟩, away, gap⟩ := zeroed flag
  have := outside.2
  unfold AwayFromWorkspace workspaceSize at away
  refine ⟨⟨bound, mapped, ?_⟩, by omega⟩
  intro k lo hi
  rw [writes k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    firstRAM, execRAM.keep (by omega) (by omega),
    storageRAM.keep (by omega) (by omega) (by omega), clear k lo hi]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
