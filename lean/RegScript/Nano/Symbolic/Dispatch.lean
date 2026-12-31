import RegScript.Nano.Symbolic.Export
import RegScript.Nano.Symbolic.Path
import RegScript.Nano.Symbolic.Sighash
import RegScript.Nano.Symbolic.Backend
import RegScript.Nano.Symbolic.BaseTarget
import RegScript.Nano.Symbolic.Constant
import RegScript.Nano.Symbolic.Policy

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

def ordinary : Ordinary := fun host os offset head =>
  let dst := head.toNat % 16
  let op := ReleaseMachine.family head
  if op.val = 11 then Frame.policy host os dst
  else if op.val = 2 then Frame.constant dst
  else if op.val = 5 then
    match ReleaseEffectFields.kind head with
    | some k => arm host os k 0
    | none => fun _ _ => .reject
  else base host os dst (hashOp os dst) (Digest.execute host.context offset dst)
    (CSource.BaseExec.wire op)

theorem ordinary_eq {env : BVExpr.Assignment} {host : Host}
    (sha : host.context.sha256 = Hash.sha256)
    (ok : host.schnorr = verifySignature) : OrdinaryCorrect ordinary env host := by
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
  schnorr := verifySignature

/-- Only the witness length is needed to construct the circuit. -/
def circuit (ctx : VM.Context) (program : Bytes) (length budget : Nat) : Predicate :=
  Program.predicate ReleaseControl.frame (backend ordinary) (releaseHost ctx program)
    program length budget

theorem circuit_eq (ctx : VM.Context) (program : Bytes) (budget : Nat) (w : Vector UInt8 n) :
    (circuit ctx program n budget).eval (assignment w) =
      (ReleaseInterpreter.run (releaseHost ctx program) program w.toList budget).isSome :=
  Program.predicate_eq ReleaseControl.frame (releaseHost ctx program) program budget w
    (backend_eq (releaseHost ctx program) w
      (ordinary_eq rfl rfl))

/-- Keep the witness length with the exported rows so replay cannot
silently supply a shorter or longer input. -/
structure Schedule (n : Nat) where
  private mk ::
  output : Nat
  rows : Array WordSchedule.Row

def Schedule.ofPredicate (n : Nat) (p : Predicate) : Schedule n :=
  let (i,rows) := WordSchedule.exportRows p
  ⟨i,rows⟩

def compileRows (ctx : VM.Context) (program : Bytes) (length budget : Nat) : Schedule length :=
  Schedule.ofPredicate length (circuit ctx program length budget)

def Schedule.eval (s : Schedule n) (w : Vector UInt8 n) : Option Bool :=
  (WordSchedule.reconstruct s.output s.rows).map (BVLogicalExpr.eval (assignment w))

theorem Schedule.eval_eq (p : Predicate) (w : Vector UInt8 n) :
    (ofPredicate n p).eval w = some (p.eval (assignment w)) :=
  (WordSchedule.exportRows_eq p).1 (assignment w)

theorem Schedule.size_le (p : Predicate) (n : Nat) :
    (ofPredicate n p).rows.size ≤ WordSchedule.Tree.rowBound p :=
  (WordSchedule.exportRows_eq p).2

/-- For a fixed hardware budget, stop before emitting an excess row.
Never retry with the larger structural representation in this mode. -/
def Schedule.within (n : Nat) (p : Predicate) (limit : Nat) : Except String (Schedule n) := do
  let (i,rows) ← WordSchedule.compile p (some limit)
  return ⟨i,rows⟩

theorem Schedule.within_eq (p : Predicate) (limit : Nat) {s : Schedule n}
    (ok : within n p limit = .ok s) :
    s.rows.size ≤ limit ∧ ∀ w : Vector UInt8 n, s.eval w = some (p.eval (assignment w)) := by
  unfold within at ok
  cases h : WordSchedule.compile p (some limit) with
  | error => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨i, rows⟩ := pair
    rw [h] at ok
    cases ok
    exact ⟨WordSchedule.compile_size p i rows limit h,
      fun w => WordSchedule.compile_correct p i rows h (assignment w)⟩

theorem dispatchRows_eq (ctx : VM.Context) (program : Bytes) (budget : Nat)
    (w : Vector UInt8 n) :
    (compileRows ctx program n budget).eval w =
      some (ReleaseInterpreter.run (releaseHost ctx program) program w.toList budget).isSome := by
  rw [compileRows, Schedule.eval_eq, circuit_eq]

end RegScript.NanoBase.Symbolic
