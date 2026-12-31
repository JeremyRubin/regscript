import WalkDequePreflight

/-! A live preflight branch supplies the directory fee, routine bodies
  and parsed main instruction list consumed by ReleaseControl.run. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace : Nat}
  {program : List UInt8} {work : Work}

variable {dir : ReleaseControl.Directory}

theorem preflightDecision.complete (live : preflightDecision program work = .inr dir) :
    ∃ cost defs main,
      ReleaseDirectory.parse program = some (dir,cost) ∧ cost ≤ work.remaining.toNat ∧
      ReleaseControl.definitionsUsing Extensions.reader dir = some (.ready defs) ∧
      ReleaseControl.scan dir none dir.main Extensions.reader = .code main := by
  cases parsed : ReleaseDirectory.parse program with
  | none => simp [preflightDecision, programDecision, parsed] at live
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    rw [parsedDecision parsed] at live
    split at live
    · contradiction
    rename_i enough
    unfold scanDecision at live
    split at live
    · rename_i complete
      cases live
      unfold classification at complete
      cases defs : ReleaseControl.definitionsUsing Extensions.reader dir with
      | none => rw [defs] at complete; contradiction
      | some result =>
        rw [defs] at complete
        cases result with
        | success => contradiction
        | ready routines =>
          change ReleaseRange.status (ReleaseControl.scan dir none dir.main Extensions.reader).status = _ at complete
          cases body : ReleaseControl.scan dir none dir.main Extensions.reader with
          | invalid | success => rw [body] at complete; contradiction
          | code main => exact ⟨cost,routines,main,rfl,by omega,rfl,rfl⟩
    contradiction

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
