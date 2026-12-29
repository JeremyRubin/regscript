import RegScript.Nano.Symbolic.Path
import RegScript.Nano.Symbolic.Sighash
import RegScript.Nano.Symbolic.Backend
import RegScript.Nano.Symbolic.BaseTarget
import RegScript.Nano.Symbolic.Constant
import RegScript.Nano.Symbolic.Schnorr

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide Frame ShaMessage
open ReleaseMachine (Host)

def hashOp (os : List Nat) (dst op : Nat) : Handler :=
  if h : op < 16 then
    match CSource.HashExec.wire ⟨op,h⟩ with
    | some .vector => hashVector os dst
    | some .path => path os dst
    | some .chain => chain os dst
    | none => fun _ _ => .reject
  else fun _ _ => .reject

theorem hashOp_eq (env : BVExpr.Assignment) (host : Host)
    (sha : host.context.sha256 = Hash.sha256) (os : List Nat) (offset dst op : Nat) :
    Frame.Correct env host.context (hashOp os dst op)
      (ReleaseMachine.baseTarget false host os.head? offset dst (.helper (.hash op))) := by
  simp only [hashOp, ReleaseMachine.baseTarget, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    cases CSource.HashExec.wire ⟨op,h⟩ with
    | none => intro args s t _; exact .none
    | some route =>
      cases route with
      | vector => exact hashVector_eq host os dst sha
      | path => exact path_eq host os dst sha
      | chain => exact chain_eq host os dst sha
  · intro args s t _; exact .none

def ordinary (schnorr : Schnorr) : Ordinary := fun host os offset head =>
  let dst := head.toNat % 16
  let op := ReleaseMachine.family head
  if op.val = 11 then Frame.policy schnorr host os dst
  else if op.val = 2 then Frame.constant dst
  else if op.val = 5 then
    match ReleaseEffectFields.kind head with
    | some k => arm schnorr host os k 0
    | none => fun _ _ => .reject
  else base host os dst (hashOp os dst) (Digest.execute host.context offset dst)
    (CSource.BaseExec.wire op)

theorem ordinary_eq {schnorr : Schnorr} {env : BVExpr.Assignment} {host : Host}
    (sha : host.context.sha256 = Hash.sha256)
    (ok : SchnorrCorrect schnorr env host) : OrdinaryCorrect (ordinary schnorr) env host := by
  intro os offset head
  simp only [ordinary, ReleaseMachine.execute]
  split
  · exact policy_eq ok os offset _
  split
  · exact constant_eq host os _
  split
  · cases ReleaseEffectFields.kind head with
    | none => intro args s t _; exact .none
    | some k => exact arm_eq ok os k 0
  · exact base_eq env host os offset _ _ _ (hashOp_eq env host sha os offset _)
       (Digest.execute_eq env host os offset _) _

/-- Transaction data and site digests are public inputs. Both implementations
use the same SHA-256 and Schnorr semantics, including for explicit curves. -/
def releaseHost (ctx : VM.Context) (program : Bytes) : Host where
  context := {ctx with sha256 := Hash.sha256}
  program := program
  schnorr d pk sig msg := some (VM.Schnorr.verify Hash.sha256 d pk sig msg)

/-- Only the witness length is needed to construct the circuit. -/
def circuit (ctx : VM.Context) (program : Bytes) (length budget : Nat) : Predicate :=
  Program.predicate (backend (ordinary Frame.schnorr)) (releaseHost ctx program)
    program length budget

theorem circuit_eq (ctx : VM.Context) (program : Bytes) (budget : Nat) (w : Vector UInt8 n) :
    (circuit ctx program n budget).eval (assignment w) =
      (ReleaseInterpreter.run (releaseHost ctx program) program w.toList budget).isSome :=
  Program.predicate_eq (releaseHost ctx program) program budget w
    (backend_eq (releaseHost ctx program) w
      (ordinary_eq rfl (Frame.schnorr_eq _ _ fun _ _ _ _ => rfl)))

theorem dispatchRows_eq (ctx : VM.Context) (program : Bytes) (budget : Nat)
    (w : Vector UInt8 n) (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile (circuit ctx program n budget) = .ok (i,rows)) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval (assignment w)) =
      some (ReleaseInterpreter.run (releaseHost ctx program) program w.toList budget).isSome := by
  rw [WordSchedule.compile_correct _ _ _ compiled, circuit_eq]

end RegScript.NanoBase.Symbolic
