import RegScript.Nano.Symbolic.Segments
import RegScript.Nano.Symbolic.JoinBits
import RegScript.Nano.Symbolic.VerifyEqual
import RegScript.Nano.Symbolic.ThreeByte
import RegScript.Nano.Symbolic.SliceFrame
import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide CSource.BaseExec
open ReleaseMachine (Host)

def base (host : Host) (os : List Nat) (dst : Nat)
    (hash : Nat → Handler) (sighash : Handler) : Target → Handler
  | .read => read dst
  | .helper (.hash op) => hash op
  | .helper .slice => Slice.handler host.program .short os dst
  | .helper .joinBits => Join.execute os dst
  | .helper .join => concat os dst
  | .helper .digits => three (Digits.execute os dst)
  | .helper .reduce => three (Reduction.execute os dst)
  | .helper .verifyEqual => VerifyEqual.execute os dst
  | .helper .sighash => sighash
  | .reject => fun _ _ => .reject

theorem base_eq (env : BVExpr.Assignment) (host : Host) (os : List Nat) (offset dst : Nat)
    (hash : Nat → Handler) (sighash : Handler)
    (hashOk : ∀ op, Correct env host.context (hash op)
      (ReleaseMachine.baseTarget false host os.head? offset dst (.helper (.hash op))))
    (sigOk : Correct env host.context sighash
      (ReleaseMachine.sigHash false host os.head? offset dst)) (target : Target) :
    Correct env host.context (base host os dst hash sighash target)
      (ReleaseMachine.baseTarget false host os.head? offset dst target) := by
  cases target with
  | read => exact read_eq dst
  | reject => intro args s t _; exact .none
  | helper arm =>
    cases arm with
    | hash op => exact hashOk op
    | slice => exact Slice.handler_eq _ _ _ _ _ _
    | joinBits => exact Join.execute_eq os dst env host.context
    | join => exact concat_eq os dst
    | digits => exact fun args _ _ h => digits_eq os dst args h
    | reduce => exact fun args _ _ h => reduce_eq os dst args h
    | verifyEqual => exact VerifyEqual.execute_eq os dst
    | sighash => exact sigOk

end RegScript.NanoBase.Symbolic.Frame
