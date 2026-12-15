import RegScript.ReleaseHost
import RegScript.ReleaseInterpreter
import RegScript.Schnorr

/-! Execute one authenticated declared-bank input against the transaction's
remaining tick balance. The host uses its authenticated decoded leaf for
SIGHASH and its original physical witness for admission. -/
namespace RegScript.ReleaseHost

def context (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (e : Envelope) : VM.Context :=
  { sha256 := Hash.sha256, sha1 := Hash.sha1, ripemd160 := Hash.ripemd160
    schnorr := VM.Schnorr.verify Hash.sha256
    sighash := Host.sighash Hash.sha256 tx idx e.leaf e.annex
    lockTime := tx.lockTime, sequence := input.sequence, version := tx.version.toNat }

def execute (tx : Host.Tx) (idx : UInt32) (e : Envelope) (ticks : Nat) :
    Option ReleaseMachine.State := do
  let input ← tx.inputs[idx.toNat]?
  let ctx := context tx idx input e
  let entry := Compute.entry e.program.length
  guard (entry ≤ ticks)
  let host : ReleaseMachine.Host := {
    context := ctx, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
    mainSize := 0, siteAt := fun _ _ => none }
  ReleaseInterpreter.run host e.program e.stream (ticks-entry)
end RegScript.ReleaseHost
