import WalkExecComparison

/-! A complete nonempty scan produces a nonempty instruction list.
  Its first debit rules out success with zero work, independently
  of which operation the packed header selects. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

open ReleaseControl

private theorem emptyScan (d : ReleaseControl.Directory) (fuel offset : Nat) (depth : Depth)
    (wire : List UInt8) (rev : List Instr)
    (scan : scanRange d none fuel offset depth wire rev Extensions.reader = .code []) :
    wire = [] ∧ rev = [] := by
  induction fuel generalizing wire rev offset depth with
  | zero =>
    cases wire with
    | nil => simpa [scanRange] using scan
    | cons => rw [scanRange] at scan; contradiction
  | succ fuel ih =>
    cases wire with
    | nil => simpa [scanRange] using scan
    | cons b bs =>
      rw [scanRange] at scan
      split at scan
      · contradiction
      · contradiction
      · obtain ⟨_, bad⟩ := ih _ _ _ _ scan; contradiction
      · obtain ⟨_, bad⟩ := ih _ _ _ _ scan; contradiction
      · split at scan
        · contradiction
        split at scan
        · obtain ⟨_, bad⟩ := ih _ _ _ _ scan; contradiction
        all_goals rename_i noCode; exact (noCode [] scan).elim
      · split at scan
        · contradiction
        dsimp only at scan
        split at scan
        · split at scan
          · obtain ⟨_, bad⟩ := ih _ _ _ _ scan; contradiction
          all_goals rename_i noCode; exact (noCode [] scan).elim
        all_goals rename_i noCode; exact (noCode [] scan).elim

theorem preflightDecision.depleted
    (live : preflightDecision program work = .inr dir) (nonempty : dir.main ≠ [])
    (cost : ReleaseDirectory.parse program = some (dir, work.remaining.toNat))
    (services : ReleaseMachine.Host → Effects ReleaseMachine.State)
    (debit : ∀ h (s : ReleaseMachine.State), s.remaining = 0 → (services h).debit 1 s = none)
    (host : ReleaseMachine.Host) (stream : List UInt8) :
    ReleaseInterpreter.runWithEffects services Extensions.reader host program stream work.remaining.toNat = none := by
  obtain ⟨_, defs, main, _, _, ready, body⟩ := preflightDecision.complete live
  unfold ReleaseInterpreter.runWithEffects
  simp only [cost, bind, Option.bind_some, guard, Nat.le_refl, ↓reduceIte, pure, ready, body]
  cases main with
  | nil => exact (nonempty (emptyScan _ _ _ _ _ _ body).1).elim
  | cons i rest =>
    simp only [execList, execInstr, Effects.located, Nat.sub_self, debit, bind, Option.bind_none]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
