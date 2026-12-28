import RegScript.Nano.Symbolic.Backend
import RegScript.Nano.Symbolic.BaseTarget
import RegScript.Nano.Symbolic.Constant
import RegScript.Nano.Symbolic.Policy

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide Frame ShaMessage
open ReleaseMachine (Host)

structure Operations where
  schnorr : Schnorr
  hash : Host → List Nat → Nat → Nat → Handler
  sighash : Host → List Nat → Nat → Nat → Handler

def ordinary (ops : Operations) : Ordinary := fun host os offset head =>
  let dst := head.toNat % 16
  let op := ReleaseMachine.family head
  if op.val = 11 then Frame.policy ops.schnorr host os dst
  else if op.val = 2 then Frame.constant dst
  else if op.val = 5 then
    match ReleaseEffectFields.kind head with
    | some k => arm ops.schnorr host os k 0
    | none => fun _ _ => .reject
  else base host os dst (ops.hash host os dst) (ops.sighash host os offset dst)
    (CSource.BaseExec.wire op)

structure Operations.Correct (ops : Operations) (env : BVExpr.Assignment) (host : Host) : Prop where
  schnorr : SchnorrCorrect ops.schnorr env host
  hash : ∀ os offset dst op, Frame.Correct env host.context (ops.hash host os dst op)
    (ReleaseMachine.baseTarget false host os.head? offset dst (.helper (.hash op)))
  sighash : ∀ os offset dst, Frame.Correct env host.context (ops.sighash host os offset dst)
    (ReleaseMachine.sigHash false host os.head? offset dst)

theorem ordinary_eq {ops : Operations} {env : BVExpr.Assignment} {host : Host}
    (ok : ops.Correct env host) : OrdinaryCorrect (ordinary ops) env host := by
  intro os offset head
  simp only [ordinary, ReleaseMachine.execute]
  split
  · exact policy_eq ok.schnorr os offset _
  split
  · exact constant_eq host os _
  split
  · cases ReleaseEffectFields.kind head with
    | none => intro args s t _; exact .none
    | some k => exact arm_eq ok.schnorr os k 0
  · exact base_eq env host os offset _ _ _ (ok.hash os offset _) (ok.sighash os offset _) _

theorem dispatchRows_eq {ops : Operations} (host : Host) (program : Bytes) (budget : Nat)
    (w : Vector UInt8 n) (ok : ops.Correct (assignment w) {host with program})
    (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile
      (Program.predicate (backend (ordinary ops)) host program n budget) = .ok (i,rows)) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval (assignment w)) =
      some (ReleaseInterpreter.run host program w.toList budget).isSome :=
  releaseRows_eq host program budget w (ordinary_eq ok) i rows compiled

end RegScript.NanoBase.Symbolic
