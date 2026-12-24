import WalkExecBankAllocate

/-! MOVE may overwrite resident register bytes. The bank descriptors
  and arena pointer live in the deque. Array reads also depend on
  their own zeroed allocation, outside the cell writer's stack. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId Verifier SourceOp ReleaseInterpreter

variable {domain : Nat → Prop} {v caller : Registers} {m a : RAM}
  {pc storage workspace slots width cost count p n addr : Nat}
  {dir : ReleaseControl.Directory} {program : List UInt8}
  {contents : RAM} {zero : Bool}

theorem firstRAM.residentMoveBanks (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (plan : backing dir slots width = .resident)
    (pool : readLE (firstRAM v (clearLengths m workspace) workspace count
      (residentBase workspace width) p n) 8 (v 10+352) = poolBase v) :
    MoveBanks domain v (firstRAM v (clearLengths m workspace) workspace count
      (residentBase workspace width) p n) workspace width (readLE m 8 (v 2+9744))
      (residentBase workspace width) (initialBanks dir.banks) := by
  intro z writes _ _ changed ptrEq lower
  unfold backing at plan
  split at plan
  · cases plan
  rename_i noArrays
  split at plan
  · obtain ⟨stack, machine⟩ := space.safe
    have := space.room
    unfold workspaceSize at stack machine this
    refine firstRAM.moveBanks data entry space parsed small
      (fun k lo hi => clearLengths.stack space k (by omega) (by omega)) ?_ ?_
      (fun flag => (noArrays flag).elim) pool writes changed ptrEq lower
    · unfold OutsideDeque residentBase
      omega
    unfold residentBase
    omega
  cases plan

theorem firstRAM.allocatedMoveBanks {origin len : Nat}
    (data : BankStorage v m dir.banks dir.bankBytes)
    (entry : DequeCaller domain v caller pc)
    (space : ArenaSpace domain v workspace slots width)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (small : count ≤ 255)
    (plan : backing dir slots width = .allocate zero) (live : storage ≠ 0)
    (fresh : FreshSources domain v storage dir origin program.length addr len workspace slots width)
    (pool : readLE (firstRAM v
      (allocationRAM (clearLengths m workspace) zero storage (storageBytes dir) contents)
      workspace count storage p n) 8 (v 10+352) = poolBase v) :
    MoveBanks domain v (firstRAM v
      (allocationRAM (clearLengths m workspace) zero storage (storageBytes dir) contents)
      workspace count storage p n) workspace width (readLE m 8 (v 2+9744))
      storage (initialBanks dir.banks) := by
  intro z writes _ _ changed ptrEq lower
  have outside := fresh.fresh.1.program.1
  have := outside.1
  refine firstRAM.moveBanks data entry space parsed small ?_ outside fresh.room ?_ pool
    writes changed ptrEq lower
  · intro k lo hi
    exact (allocationRAM.outside (by omega)).trans (clearLengths.stack space k (by omega) (by omega))
  intro flag
  rw [backing, if_pos flag] at plan
  cases plan
  obtain ⟨bound, mapped, gap⟩ := fresh.arrays flag
  exact ⟨⟨bound, mapped, fun _ lo hi => allocationRAM.zeroed live lo hi⟩, fresh.fresh.2, gap⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
