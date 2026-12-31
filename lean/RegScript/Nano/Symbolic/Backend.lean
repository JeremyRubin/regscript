import RegScript.Nano.Symbolic.Select
import RegScript.Nano.Symbolic.BankOp
import RegScript.Nano.Symbolic.Operands
import RegScript.ReleaseInterpreter

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide ShaMessage
open ReleaseMachine (Host)

abbrev Ordinary := Host → Calls.Ordinary State

def backend (ops : Ordinary) : Program.Backend State where
  compiler host d := Calls.compiler d services readSource bankOp (ops host)
    Select.join
  start := start
  exhausted := exhausted

theorem services_eq (env : BVExpr.Assignment) (host : Host) :
    Calls.Correct env (Represents env host.context) services (ReleaseInterpreter.effects host) := by
  refine ⟨fun k _ _ h => debit_eq k h, fun _ _ h => dispatch_eq h,
    fun sel n _ _ h => move_eq sel n h, ?_, fun dst v _ _ h => write_eq dst v h,
    fun mask _ _ _ _ h r => restore_eq mask h r⟩
  intro id age s t h
  change (peek id age s).map (readValue env) = (ReleaseMachine.peek id age t).map Prod.fst
  rw [peek_eq id age h, Option.map_map]
  rfl

def OrdinaryCorrect (ops : Ordinary) (env : BVExpr.Assignment) (host : Host) : Prop :=
  ∀ os offset head, Frame.Correct env host.context (ops host os offset head)
    (ReleaseMachine.execute host os offset head)

theorem backend_eq {ops : Ordinary} (host : Host) (w : Vector UInt8 n)
    (ok : OrdinaryCorrect ops (assignment w) host) :
    Program.Correct (backend ops) ReleaseInterpreter.effects host w
      (Represents (assignment w) host.context) := by
  refine ⟨?_, start_eq w host.context, fun _ _ h => exhausted_eq h⟩
  intro d
  exact Calls.compiler_correct d (services_eq (assignment w) host) readSource bankOp (ops host)
    (fun os sel _ _ h => readSource_eq os sel h)
    (fun os dst kind id age _ _ h => bankOp_eq os dst kind id age h) ok (Select.join_eq _ _)

theorem releaseRows_eq {ops : Ordinary} (host : Host) (program : Bytes) (budget : Nat)
    (w : Vector UInt8 n) (ok : OrdinaryCorrect ops (assignment w) {host with program})
    (i : Nat) (rows : Array WordSchedule.Row)
    (compiled : WordSchedule.compile (Program.predicate ReleaseControl.frame (backend ops) host program n budget) =
      .ok (i,rows)) :
    (WordSchedule.reconstruct i rows).map (BVLogicalExpr.eval (assignment w)) =
      some (ReleaseInterpreter.run host program w.toList budget).isSome :=
  Program.rows_eq ReleaseControl.frame host program budget w (backend_eq _ w ok) i rows compiled

end RegScript.NanoBase.Symbolic
