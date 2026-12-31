import RegScript.Extensions.Instructions
import WalkExecEmptyPaths
import RegScript.ReleaseInterpreter.Run

/-! Relate the observable early Boolean and empty execution directly
  to the release interpreter with any choice of operation services.
  These cases never dispatch an instruction. -/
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

open ReleaseInterpreter
variable {ok : Bool} {stream : List UInt8}

theorem preflightDecision.returned (early : preflightDecision program work = .inl ok)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : List UInt8) :
    (runWithEffects services Extensions.reader host program stream work.remaining.toNat).isSome =
      ok := by
  unfold runWithEffects
  cases parsed : ReleaseDirectory.parse program with
  | none =>
    have invalid : preflightDecision program work = .inl false := by
      simp [preflightDecision, programDecision, parsed]
    rw [invalid] at early
    cases early
    rfl
  | some pair =>
    obtain ⟨d,cost⟩ := pair
    rw [parsedDecision parsed] at early
    by_cases enough : cost ≤ work.remaining.toNat
    · rw [if_neg (by omega), scanDecision] at early
      simp only [bind, Option.bind_some, guard, enough, ↓reduceIte, pure]
      unfold classification at early
      cases defs : ReleaseControl.definitionsUsing Extensions.reader d with
      | none => rw [defs] at early; cases early; rfl
      | some result =>
        rw [defs] at early
        cases result with
        | success => cases early; rfl
        | ready routines =>
          cases body : ReleaseControl.scan d none d.main Extensions.reader with
          | invalid | success | code _ =>
            rw [body] at early
            cases early <;> rfl
    rw [if_pos (by omega)] at early
    cases early
    simp [guard, enough, failure]

theorem preflightDecision.empty (live : preflightDecision program work = .inr dir)
    (empty : dir.main = []) (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) (stream : List UInt8) :
    (runWithEffects services Extensions.reader host program stream work.remaining.toNat).isSome =
      stream.isEmpty := by
  obtain ⟨cost, defs, main, parsed, enough, ready, _⟩ := preflightDecision.complete live
  unfold runWithEffects
  simp only [parsed, bind, Option.bind_some, guard, enough, ↓reduceIte, pure, ready]
  have scan : ReleaseControl.scan dir none dir.main Extensions.reader = .code [] := by
    rw [empty]; rfl
  rw [scan]
  cases stream <;> rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
