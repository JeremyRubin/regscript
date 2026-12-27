import WalkExecCallerBytes
import WalkExecBankAllocate

/-! Both backing paths give writable, disjoint bank storage. A
  successful allocation carries its own mapping. The resident path
  uses the checked capacity and the caller's workspace mapping. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

inductive BankPlan (domain : Nat → Prop) (v : Registers) (dir : ReleaseControl.Directory)
    (origin n addr len workspace slots width : Nat) : Nat → Nat → Prop where
  | resident (fits : storageBytes dir ≤ slots*width) :
      BankPlan domain v dir origin n addr len workspace slots width 0 (residentBase workspace width)
  | allocated {p : Nat} (live : p ≠ 0)
      (fresh : FreshSources domain v p dir origin n addr len workspace slots width) :
      BankPlan domain v dir origin n addr len workspace slots width p p

structure BankBacking (domain : Nat → Prop) (v : Registers) (owner : Nat)
    (dir : ReleaseControl.Directory) (origin n addr len workspace width storage : Nat) : Prop where
  address : storage = bankBase workspace width owner
  bound : storage+storageBytes dir < 2^64
  mapped : Mapped domain (storageBytes dir) storage
  stack : storage+storageBytes dir ≤ v 2-execStackDepth ∨ v 2+22576 ≤ storage
  machine : storage+storageBytes dir ≤ v 10 ∨ v 10+352 ≤ storage
  workspace : storage+storageBytes dir ≤ workspace ∨ workspace+(3080+15*width) ≤ storage
  wire : origin+n ≤ storage ∨ storage+storageBytes dir ≤ origin
  rom : addr+len ≤ storage ∨ storage+storageBytes dir ≤ addr

variable {domain : Nat → Prop} {v : Registers} {dir : ReleaseControl.Directory}
  {origin n addr len workspace slots width storage owner : Nat}

theorem backing.fits (plan : backing dir slots width = .resident) :
    storageBytes dir ≤ slots*width := by
  unfold backing at plan
  split at plan
  · cases plan
  split at plan
  · assumption
  cases plan

theorem BankPlan.backing
    (plan : BankPlan domain v dir origin n addr len workspace slots width owner storage)
    (space : ArenaSpace domain v workspace slots width)
    (apart : WorkspaceSeparation workspace slots width origin n addr len)
    (gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace)
    (endPtr : workspace+workspaceSize slots width < 2^64) :
    BankBacking domain v owner dir origin n addr len workspace width storage := by
  cases plan with
  | resident fits =>
    have machine := space.safe.2
    have wire := apart.wire
    have rom := apart.rom
    unfold AwayFromWorkspace at wire rom
    unfold workspaceSize at gap endPtr machine wire rom
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals unfold residentBase
    · omega
    · exact fun k lo hi => space.mapped k (by omega) (by unfold workspaceSize; omega)
    all_goals omega
  | allocated live fresh =>
    have work := fresh.fresh.2
    unfold AwayFromWorkspace workspaceSize at work
    exact ⟨(if_neg live).symm, fresh.bound, fresh.mapped, fresh.stack, fresh.fresh.1.program.1.2,
      by omega, fresh.fresh.1.program.2, fresh.fresh.1.constants⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
