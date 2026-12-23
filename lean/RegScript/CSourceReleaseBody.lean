import RegScript.CSource.Directory.Preflight
import RegScript.ReleaseRoutineScan
import RegScript.ReleaseInterpreter
import RegScript.PooledEntry

namespace RegScript.ReleaseInterpreter

open ReleaseControl ReleaseMachine

/-- A body entry using the source-derived C directory, incremental budget
debits, streamed definition scans and translated ordinary instruction arms.
Framing, bank storage and the enclosing execution walk are structured. -/
def translated (host : ReleaseMachine.Host) (program stream : Bytes)
    (remaining : Nat) : Option State := do
  match ← ReleaseDirectory.preflight scanDefinition ReleaseDirectory.routineMarker remaining program with
  | .marker d left => return {banks := d.banks.map ReleaseInterpreter.freshBank,stream,remaining := left}
  | .ready a =>
    let d := a.directory
    let start : State := {banks := d.banks.map freshBank, stream, remaining := a.remaining}
    match scan d false d.main with
    | .invalid => none
    | .success => some start
    | .code main =>
      let host := {host with program}
      let e := Effects.located {effects host with ordinary := sourceOrdinary host} d
      let result ← execList e (invoke e a.summaries) [] 0 start main
      guard result.stream.isEmpty
      return result

/-- This equality holds on every byte string, including malformed directories,
callee or main failures, an early SUCCESS and a partially exhausted budget. -/
theorem translated_eq (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    translated host program stream remaining = run host program stream remaining := by
  have ops (host : ReleaseMachine.Host) : sourceOrdinary host = ordinary host := by
    funext ords offset h
    exact sourceOrdinary_eq host ords offset h
  unfold translated run runUsing runWithEffects
  rw [ReleaseDirectory.preflight_eq]
  cases p : ReleaseDirectory.parse program with
  | none => rfl
  | some pair =>
    obtain ⟨d, cost⟩ := pair
    simp only [bind, Option.bind_some]
    by_cases enough : cost ≤ remaining
    · simp only [guard, enough, if_true, pure, Option.bind_some]
      rw [ReleaseDirectory.scanRows_eq]
      unfold definitionsUsing
      cases defs : scanDefinitions summarize (fun b => scan d true b) d.routines with
      | none => rfl
      | some routines =>
        cases routines <;> simp only [Option.map_some,Option.bind_some,ops] <;> rfl
    · simp [guard, enough, failure]

/-- Project the machine counters into the public pooled receipt. Failed
execution publishes no partial state. Entry work was already paid by C. -/
def bodyReceipt (entry : PooledEntry.Receipt) (s : State) : PooledEntry.Receipt :=
  { remaining := s.remaining.toUInt32
    spent := entry.spent + (entry.remaining.toNat-s.remaining).toUInt32
    dispatches := s.dispatched.toUInt32
    hashCalls := s.hashCalls.toUInt32
    hashBlocks := s.hashBlocks.toUInt32 }

def bodyServices (body : ReleaseMachine.Host → Bytes → Bytes → Nat → Option State)
    (host : ReleaseMachine.Host) (authenticate : Bytes → Bytes → Option Bytes → Bool)
    (finish : Bool) : PooledEntry.Services where
  authenticate
  finish
  runDeque := fun input entry =>
    (body host input.decoded input.stream entry.remaining.toNat).map (bodyReceipt entry)

/-- Replacing the directory and ordinary operations under the imported pooled
entry preserves its public success flag, full receipt, and caller balance. -/
theorem pooled_translated_eq (host : ReleaseMachine.Host)
    (authenticate : Bytes → Bytes → Option Bytes → Bool) (finish : Bool)
    (e : PooledEntry.Input) (ticks : UInt32) :
    PooledEntry.pooled e ticks (bodyServices translated host authenticate finish) =
      PooledEntry.pooled e ticks (bodyServices run host authenticate finish) := by
  have eq : translated = run := funext fun h => funext fun p => funext fun s => funext (translated_eq h p s)
  rw [eq]

end RegScript.ReleaseInterpreter
