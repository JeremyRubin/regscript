import RegScript.ExecutionActive
import RegScript.ExecutionVerifier

/-! Relate the actual VM to the forward slot buffer. A trace is a
proof witness, never allocated by the interpreter. -/
namespace RegScript.ExecutionReads

open Zstd.PageRead

/-- The resident verifier can check a BATCH header and its first call
record in one span. No callee runs between these adjacent fields.
Splitting at any byte preserves both failure and the next frontier. -/
theorem span_append (tape : ByteArray) (size frontier start left right : Nat) :
    span tape size frontier start (left + right) =
      (span tape size frontier start left).bind fun f =>
        span tape size f (start + left) right := by
  simp only [span_eq, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc, check_append]

def offsets (fields : Fields) : List Nat :=
  fields.flatMap fun ⟨pos,len⟩ => (List.range len).map (pos + ·)

theorem replay_eq (tape : ByteArray) (size : Nat) (fields : Fields) (frontier : Nat) :
    replayFields (span tape size) frontier fields = check tape size frontier (offsets fields) := by
  rw [span_reader]
  induction fields generalizing frontier with
  | nil => rfl
  | cons field tail ih =>
    obtain ⟨pos, len⟩ := field
    simp only [replayFields, List.foldlM_cons, Option.bind_eq_bind] at ih ⊢
    simp only [offsets, List.flatMap_cons, check_append, byteReader]
    exact congrArg (Option.bind _) (funext ih)

/-- The program, witness and starting state determine a single
sequence of logical offsets. The schedule may reject that sequence
but cannot steer the interpreter onto a different path. -/
def Trace (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat)
    (xs : List Nat) : Prop :=
  ∀ (tape : ByteArray) (frontier : Nat),
    body host program stream remaining (span tape program.length) frontier =
      (ReleaseInterpreter.run host program stream remaining).bind fun state =>
        (check tape program.length frontier xs).map (state, ·)

theorem trace_exists (host : ReleaseMachine.Host) (program stream : Bytes) (remaining : Nat) :
    ∃ xs, Trace host program stream remaining xs := by
  obtain ⟨fields, eq⟩ := body_projects host program stream remaining
  exact ⟨offsets fields, fun _ _ => by rw [eq, replay_eq]⟩

variable {host : ReleaseMachine.Host} {program args : Bytes} {remaining : Nat} {xs : List Nat}

theorem Trace.accepted (trace : Trace host program args remaining xs) (tape : ByteArray)
    (state : ReleaseMachine.State) :
    run (some tape) host program args remaining = some state ↔
      ReleaseInterpreter.run host program args remaining = some state ∧
        ∃ stop, check tape program.length 0 xs = some stop := by
  rw [run, ← span.eq_def, trace tape 0]
  cases ReleaseInterpreter.run host program args remaining <;>
    cases check tape program.length 0 xs <;> simp

/-- The active interpreter fixes its reads once transaction data and
authenticated sibling paths have also been supplied. -/
def ActiveTrace (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (program stream : Bytes) (remaining : Nat) (xs : List Nat) : Prop :=
  ∀ (tape : ByteArray) (frontier : Nat),
    activeBody ctx host program stream remaining (span tape program.length) frontier =
      (Extensions.run ctx host program stream remaining).bind fun state =>
        (check tape program.length frontier xs).map (state, ·)

theorem activeTrace_exists (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (program stream : Bytes) (remaining : Nat) :
    ∃ xs, ActiveTrace ctx host program stream remaining xs := by
  obtain ⟨fields, eq⟩ := activeBody_projects ctx host program stream remaining
  exact ⟨offsets fields, fun _ _ => by rw [eq, replay_eq]⟩

variable {ctx : Extensions.TxGet.Context}

theorem ActiveTrace.accepted (trace : ActiveTrace ctx host program args remaining xs)
    (tape : ByteArray) (state : ReleaseMachine.State) :
    activeRun ctx (some tape) host program args remaining = some state ↔
      Extensions.run ctx host program args remaining = some state ∧
        ∃ stop, check tape program.length 0 xs = some stop := by
  rw [activeRun, ← span.eq_def, trace tape 0]
  cases Extensions.run ctx host program args remaining <;>
    cases check tape program.length 0 xs <;> simp

/-- Replace logical reads by the physical replay of all intervening
pages. A successful execution reads the original bytes in order from
the installed slots, even with arbitrary initial contents. -/
theorem ActiveTrace.physical (trace : ActiveTrace ctx host program args remaining xs)
    (tape : ByteArray) (initial : FourHNative.Memory) (state : ReleaseMachine.State)
    (nonempty : 0 < program.length) :
    let bytes : FourHNative.Memory := fun i => program[i]?.getD 0
    activeRun ctx (some tape) host program args remaining = some state ↔
      Extensions.run ctx host program args remaining = some state ∧
        ∃ stop, stream tape program.length bytes (start tape program.length initial bytes) xs =
          some (stateAt tape program.length initial bytes stop, xs.map bytes) := by
  dsimp only
  rw [trace.accepted, start_eq _ _ _ _ nonempty, stream_eq]
  cases check tape program.length 0 xs with
  | none => simp
  | some f =>
    exact and_congr_right fun _ => iff_of_true ⟨f,rfl⟩ ⟨f,rfl⟩

end RegScript.ExecutionReads
