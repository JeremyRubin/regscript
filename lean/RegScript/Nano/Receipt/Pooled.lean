import RegScript.Nano.Receipt.ReceiptOutput
import RegScript.Nano.Admission.EntryReceipt
import RegScript.CSourceReleasePublic

namespace RegScript.NanoBase.Pooled
open PooledEntry

/-- The public transaction wrapper has already authenticated these items.
Entry still checks the physical budget before handing the body its balance. -/
def run (body : CSource.ReleasePublic.Body) (host : ReleaseMachine.Host)
    (items : List Bytes) (size : Nat) (ticks : UInt32) : Observation :=
  ((do
    let e ← CSource.ReleasePublic.unpack items (some size)
    let initial ← EntryProgram.initial e ticks
    let s ← body host e.decoded e.stream initial.remaining.toNat
    return FinalReceipt.fromState initial s) : Option Observation).getD CSource.ReleasePublic.zero

theorem run_eq (body : CSource.ReleasePublic.Body) (host : ReleaseMachine.Host)
    (items : List Bytes) (size : Nat) (ticks : UInt32) :
    run body host items size ticks =
      CSource.ReleasePublic.pooled body host (fun _ _ _ => true) true items size (some ticks) := by
  unfold run CSource.ReleasePublic.pooled
  cases CSource.ReleasePublic.unpack items (some size) with
  | none => rfl
  | some e =>
    simp only [EntryProgram.initial_eq, FinalReceipt.fromState_eq]
    unfold PooledEntry.pooled verifyInput ReleaseInterpreter.bodyServices
    by_cases good : e.admissible ticks = true
    · simp [guard, good]
      cases PooledEntry.atEntry e.decoded.length ticks with
      | none => rfl
      | some i =>
        simp only [Option.bind_some]
        cases body host e.decoded e.stream i.remaining.toNat <;> rfl
    · simp [guard, good, failure]; rfl

end RegScript.NanoBase.Pooled
