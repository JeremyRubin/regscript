import RegScript.Nano.Symbolic.Dispatch
import RegScript.ReleaseSpend

namespace RegScript.NanoBase.Symbolic.Spend
open Std.Tactic.BVDecide ShaMessage

/-- The annex includes its tag, as in the authenticated release envelope.
Only the decoded leaf and public transaction data enter compilation. -/
def leaf (program : Bytes) : Bytes :=
  Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes program)

/-- Execution of the instruction subset implemented by the historical
Nano circuit. The public spend interpreter also handles transaction
reads, framed vectors and the direct CHAIN selectors. -/
def execute (tx : Host.Tx) (idx : UInt32) (e : ReleaseHost.Envelope) (ticks : Nat) :
    Option ReleaseMachine.State := do
  let input ← tx.inputs[idx.toNat]?
  let ctx := ReleaseHost.context tx idx input e
  let entry := Compute.entry e.program.length
  guard (entry ≤ ticks)
  let host : ReleaseMachine.Host := {
    context := ctx, program := e.program, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg) }
  ReleaseInterpreter.run host e.program e.stream (ticks-entry)

def circuit (tx : Host.Tx) (idx : UInt32) (program : Bytes) (annex : Option Bytes)
    (length ticks : Nat) : Predicate :=
  match tx.inputs[idx.toNat]? with
  | none => .const false
  | some input =>
    if Compute.entry program.length ≤ ticks then
      let ctx := ReleaseHost.context tx idx input ⟨program, [], leaf program, annex, 0, none⟩
      Symbolic.circuit ctx program length (ticks - Compute.entry program.length)
    else .const false

theorem circuit_eq (tx : Host.Tx) (idx : UInt32) (e : ReleaseHost.Envelope)
    (ticks : Nat) (bound : e.leaf = leaf e.program) (w : Vector UInt8 n) :
    (circuit tx idx e.program e.annex n ticks).eval (assignment w) =
      (execute tx idx {e with stream := w.toList} ticks).isSome := by
  unfold circuit execute
  simp only [bound]
  cases tx.inputs[idx.toNat]? with
  | none => rfl
  | some input =>
    by_cases enough : Compute.entry e.program.length ≤ ticks
    · simp only [enough, ↓reduceIte, guard]
      exact Symbolic.circuit_eq _ _ _ _
    · simp [enough, guard, failure, BVLogicalExpr.eval]

theorem authenticated_eq (tx : Host.Tx) (idx : UInt32) (ticks : Nat)
    {decode : ReleaseHost.Decoder} {items : List Bytes} {e : ReleaseHost.Envelope}
    (authenticated : (tx.inputs[idx.toNat]?.bind fun input =>
      ReleaseHost.authenticateWith decode input.spent items) = some e) :
    (circuit tx idx e.program e.annex e.stream.length ticks).eval
      (assignment e.stream.toArray.toVector) = (execute tx idx e ticks).isSome := by
  have bound : e.leaf = leaf e.program := by
    obtain ⟨input, _, authenticated⟩ := Option.bind_eq_some_iff.mp authenticated
    unfold ReleaseHost.authenticateWith ReleaseHost.authenticateUsing at authenticated
    repeat' first | contradiction | split at authenticated
    all_goals
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at authenticated
      obtain ⟨_, _, _, _, _, _, rfl⟩ := authenticated
      rfl
  simpa using circuit_eq tx idx e ticks bound e.stream.toArray.toVector

def compileRows (tx : Host.Tx) (idx : UInt32) (program : Bytes) (annex : Option Bytes)
    (length ticks : Nat) : Schedule length :=
  Schedule.ofPredicate length (circuit tx idx program annex length ticks)

theorem rows_eq (tx : Host.Tx) (idx : UInt32) (ticks : Nat)
    {decode : ReleaseHost.Decoder} {items : List Bytes} {e : ReleaseHost.Envelope}
    (authenticated : (tx.inputs[idx.toNat]?.bind fun input =>
      ReleaseHost.authenticateWith decode input.spent items) = some e) :
    (compileRows tx idx e.program e.annex e.stream.length ticks).eval
      e.stream.toArray.toVector = some (execute tx idx e ticks).isSome := by
  rw [compileRows, Schedule.eval_eq, authenticated_eq tx idx ticks authenticated]

end RegScript.NanoBase.Symbolic.Spend
