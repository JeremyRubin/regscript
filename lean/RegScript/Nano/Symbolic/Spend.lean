import RegScript.Nano.Symbolic.ActiveDispatch
import RegScript.ReleaseSpend

namespace RegScript.NanoBase.Symbolic.Spend
open Std.Tactic.BVDecide ShaMessage

/-- The annex includes its tag, as in the authenticated release envelope.
Only the decoded leaf and public transaction data enter compilation. -/
def leaf (program : Bytes) : Bytes :=
  Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes program)

def circuit (tx : Host.Tx) (idx : UInt32)
    (paths : Fin tx.inputs.length → Option Extensions.TxGet.AuthenticatedPath)
    (program : Bytes) (annex : Option Bytes) (length ticks : Nat) : Predicate :=
  if h : idx.toNat < tx.inputs.length then
    if Compute.entry program.length ≤ ticks then
      let ctx := ReleaseHost.context tx idx tx.inputs[idx.toNat]
        ⟨program, [], leaf program, annex, 0, none⟩
      activeCircuit ⟨tx, ⟨idx.toNat,h⟩, annex.isSome, paths⟩ ctx program length
        (ticks - Compute.entry program.length)
    else .const false
  else .const false

theorem circuit_eq (tx : Host.Tx) (idx : UInt32) (e : ReleaseHost.Envelope)
    (paths : Fin tx.inputs.length → Option Extensions.TxGet.AuthenticatedPath)
    (ticks : Nat) (bound : e.leaf = leaf e.program) (w : Vector UInt8 n) :
    (circuit tx idx paths e.program e.annex n ticks).eval (assignment w) =
      (ReleaseHost.execute tx idx {e with stream := w.toList} paths ticks).isSome := by
  unfold circuit ReleaseHost.execute
  simp only [bound]
  split
  · by_cases enough : Compute.entry e.program.length ≤ ticks
    · simp only [enough, ↓reduceIte, guard]
      exact activeCircuit_eq _ _ _ _ _
    · simp [enough, guard, failure, BVLogicalExpr.eval]
  · rfl

theorem authenticated_eq (tx : Host.Tx) (idx : UInt32) (ticks : Nat)
    (paths : Fin tx.inputs.length → Option Extensions.TxGet.AuthenticatedPath)
    {decode : ReleaseHost.Decoder} {items : List Bytes} {e : ReleaseHost.Envelope}
    (authenticated : (tx.inputs[idx.toNat]?.bind fun input =>
      ReleaseHost.authenticateWith decode input.spent items) = some e) :
    (circuit tx idx paths e.program e.annex e.stream.length ticks).eval
      (assignment e.stream.toArray.toVector) = (ReleaseHost.execute tx idx e paths ticks).isSome := by
  have bound : e.leaf = leaf e.program := by
    obtain ⟨input, _, authenticated⟩ := Option.bind_eq_some_iff.mp authenticated
    unfold ReleaseHost.authenticateWith ReleaseHost.authenticateUsing at authenticated
    repeat' first | contradiction | split at authenticated
    all_goals
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at authenticated
      obtain ⟨_, _, _, _, _, _, rfl⟩ := authenticated
      rfl
  simpa using circuit_eq tx idx e paths ticks bound e.stream.toArray.toVector

def compileRows (tx : Host.Tx) (idx : UInt32)
    (paths : Fin tx.inputs.length → Option Extensions.TxGet.AuthenticatedPath)
    (program : Bytes) (annex : Option Bytes) (length ticks : Nat) : Schedule length :=
  Schedule.ofPredicate length (circuit tx idx paths program annex length ticks)

theorem rows_eq (tx : Host.Tx) (idx : UInt32) (ticks : Nat)
    (paths : Fin tx.inputs.length → Option Extensions.TxGet.AuthenticatedPath)
    {decode : ReleaseHost.Decoder} {items : List Bytes} {e : ReleaseHost.Envelope}
    (authenticated : (tx.inputs[idx.toNat]?.bind fun input =>
      ReleaseHost.authenticateWith decode input.spent items) = some e) :
    (compileRows tx idx paths e.program e.annex e.stream.length ticks).eval
      e.stream.toArray.toVector = some (ReleaseHost.execute tx idx e paths ticks).isSome := by
  rw [compileRows, Schedule.eval_eq, authenticated_eq tx idx ticks paths authenticated]

end RegScript.NanoBase.Symbolic.Spend
