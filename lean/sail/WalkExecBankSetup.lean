import WalkExecBankInitial
import WalkExecLaunch

/-! Installing cursors and the first reader preserves descriptor
  rows and freshly zeroed array contents. Reused storage has no arrays. -/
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

theorem firstRAM.bankView (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (same : ∀ k, v 2+8184 ≤ k → k < v 2+9752 → a k = m k)
    (outside : OutsideDeque v storage (storageBytes dir))
    (room : storage+storageBytes dir ≤ 2^64)
    (zeroed : arrayFlag dir = true → Cleared domain a storage (storageBytes dir) ∧
      AwayFromWorkspace workspace slots width storage (storageBytes dir) ∧
      (storage+storageBytes dir ≤ v 2-704 ∨ v 2+22576 ≤ storage))
    (pool : readLE (firstRAM v a workspace count storage p n) 8 (v 10+352) = poolBase v) :
    BankView domain v (firstRAM v a workspace count storage p n)
      (readLE m 8 (v 2+9744)) storage (initialBanks dir.banks) := by
  have := space.safe.1
  have := space.headerSize
  have := storageBytes.positive parsed
  have ptr := firstRAM.pointers (m := a) (p := p) (n := n) space small
    (show storage < 2^64 by omega)
  intro z t writes machine scratch
  refine data.initial entry parsed ?_ pool ptr.arena outside room ?_ writes machine scratch
  · intro k lo hi
    rw [firstRAM, execRAM.keep (by omega) (by omega),
      storageRAM.keep (by omega) (by omega) (by omega), same k lo hi]
  · intro flag
    obtain ⟨⟨bound, mapped, zero⟩, away, stack⟩ := zeroed flag
    have := outside.1
    unfold AwayFromWorkspace at away
    refine ⟨⟨bound, mapped, ?_⟩, stack⟩
    intro k lo hi
    rw [firstRAM, execRAM.keep (by omega) (by omega),
      storageRAM.keep (by omega) (by omega) (by omega), zero k lo hi]

theorem firstRAM.residentBanks (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (plan : backing dir slots width = .resident)
    (pool : readLE (firstRAM v (clearLengths m workspace) workspace count
      (residentBase workspace width) p n) 8 (v 10+352) = poolBase v) :
    BankView domain v (firstRAM v (clearLengths m workspace) workspace count
      (residentBase workspace width) p n) (readLE m 8 (v 2+9744))
      (residentBase workspace width) (initialBanks dir.banks) := by
  intro z t writes equal scratch
  unfold backing at plan
  split at plan
  · cases plan
  rename_i noArrays
  split at plan
  · obtain ⟨stack, machine⟩ := space.safe
    have := space.room
    unfold workspaceSize at stack machine this
    refine firstRAM.bankView data entry space parsed small
      (fun k lo hi => clearLengths.stack space k (by omega) (by omega)) ?_ ?_
      (fun flag => (noArrays flag).elim) pool writes equal scratch
    · unfold OutsideDeque residentBase
      omega
    unfold residentBase
    omega
  cases plan

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
