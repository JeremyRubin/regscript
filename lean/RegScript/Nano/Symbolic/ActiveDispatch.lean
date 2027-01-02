import RegScript.Nano.Symbolic.ActiveTap
import RegScript.Nano.Symbolic.ActiveStream
import RegScript.Nano.Symbolic.Dispatch

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide ShaMessage
open ReleaseMachine (Host)
open Extensions (Opcode)

namespace Frame

def active (op : Opcode) (tx : Extensions.TxGet.Context) (os : List Nat) (dst : Nat) : Handler :=
  match op with
  | .trim => trim os
  | .loadPath => region fun id => readNumber os (loadPath tx id)
  | .txGet => txGet tx os dst
  | .stream => activeStream os dst
  | .join => activeJoin os dst
  | .chain => activeChain os dst
  | .tapBranch => nextByte fun _ => nextByte fun sel => selected os sel fun node =>
      region fun id => readNumber os fun count =>
      if h : dst < 15 then tapBranch ⟨dst,h⟩ node id count else fun _ _ => .reject
  | .initial => initial dst

theorem active_eq (env : BVExpr.Assignment) (op : Opcode) (host : Host)
    (sha : host.context.sha256 = Hash.sha256) (tx : Extensions.TxGet.Context) (os : List Nat) (dst : Nat) :
    Correct env host.context (active op tx os dst) (op.perform tx host os.head? dst) := by
  cases op with
  | trim => exact trim_eq os
  | loadPath => exact region_eq fun id => readNumber_eq os (loadPath_eq tx id)
  | txGet => exact txGet_eq tx os dst
  | stream => exact activeStream_eq os dst
  | join => exact activeJoin_eq os dst
  | chain => exact activeChain_eq host os dst sha
  | tapBranch =>
    unfold active Opcode.perform
    refine nextByte_eq fun _ => nextByte_eq fun sel => selected_eq os sel fun node => region_eq fun id =>
      readNumber_eq os fun count => ?_
    split
    · exact tapBranch_eq _ node id count
    · intro args s t _
      exact .none
  | initial => exact initial_eq tx host os dst

end Frame

def activeOrdinary (tx : Extensions.TxGet.Context) : Ordinary := fun host os offset head args =>
  match Extensions.opcode head args with
  | some op =>
    match op.operands args with
    | some fields => Frame.active op tx os (head.toNat % 16) fields
    | none => fun _ => .reject
  | none =>
    match Extensions.Packing.operands head args with
    | some (h, operands) => ordinary host os offset h operands
    | none => fun _ => .reject

theorem activeBackend_eq (tx : Extensions.TxGet.Context) (host : Host) (w : Vector UInt8 n)
    (sha : host.context.sha256 = Hash.sha256) (sig : host.schnorr = Frame.verifySignature) :
    Program.Correct (backend (activeOrdinary tx)) (Extensions.services tx) host w
      (Represents (assignment w) host.context) := by
  refine ⟨?_, start_eq w host.context, fun _ _ h => exhausted_eq h⟩
  intro d
  have base := services_eq (assignment w) host
  have ok : Calls.Correct (assignment w) (Represents (assignment w) host.context)
      services (Extensions.services tx host) :=
    ⟨base.debit, base.dispatch, base.move, base.peek, base.write, base.restore⟩
  refine Calls.compiler_correct d ok readSource bankOp (activeOrdinary tx host)
    (fun os sel _ _ h => readSource_eq os sel h)
    (fun os dst kind id age _ _ h => bankOp_eq os dst kind id age h) ?_ (Select.join_eq _ _)
  intro os offset head args s t h
  simp only [activeOrdinary, Extensions.services]
  cases Extensions.opcode head args with
  | some op =>
    dsimp only
    cases op.operands args with
    | none => exact .none
    | some fields => exact Frame.active_eq _ op host sha tx os _ fields s t h
  | none =>
    cases Extensions.Packing.operands head args with
    | none => exact .none
    | some pair => exact ordinary_eq sha sig os offset pair.1 pair.2 s t h

/-- Both routine preflight and the main scan classify instructions under
the same reader as the public spend. The transaction and its authenticated
path provider are fixed while witness bytes remain symbolic. -/
def activeCircuit (tx : Extensions.TxGet.Context) (ctx : VM.Context) (program : Bytes)
    (length budget : Nat) : Predicate :=
  Program.predicate Extensions.reader (backend (activeOrdinary tx)) (releaseHost ctx program)
    program length budget

theorem activeCircuit_eq (tx : Extensions.TxGet.Context) (ctx : VM.Context) (program : Bytes)
    (budget : Nat) (w : Vector UInt8 n) :
    (activeCircuit tx ctx program n budget).eval (assignment w) =
      (Extensions.run tx (releaseHost ctx program) program w.toList budget).isSome :=
  Program.predicate_eq Extensions.reader (releaseHost ctx program) program budget w
    (activeBackend_eq tx (releaseHost ctx program) w rfl rfl)

end RegScript.NanoBase.Symbolic
