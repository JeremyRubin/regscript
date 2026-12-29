import RegScript.Nano.Symbolic.Literal
import RegScript.ReleaseConstant

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def specialString (dst : Nat) : Handler :=
  nextByte fun _ => compact fun id =>
    decoded ReleaseMachine.specialStrings[id.toNat]? fun bs =>
      charge 4 (writeBytes dst bs)

theorem specialString_eq (dst : Nat) :
    Correct env ctx (specialString dst) (ReleaseMachine.specialString false dst) := by
  simp only [specialString, ReleaseMachine.specialString, CSource.ReleaseEffects.choose_eq,
    CSource.ReleaseEffects.compactCode_eq, ReleaseMachine.effects]
  exact nextByte_eq fun _ => compact_eq fun _ =>
    decoded_eq _ fun bs => charge_eq _ (writeBytes_eq dst bs)

def constant (dst : Nat) : Handler := fun args =>
  if args.head? = some 255 then specialString dst args else inlineBytes dst args

theorem constant_eq (host : ReleaseMachine.Host) (os : List Nat) (dst : Nat) :
    Correct env ctx (constant dst) (ReleaseMachine.constant false host os dst) := by
  intro args s t h
  simp only [constant, ReleaseMachine.constant, StateT.run]
  split
  · exact specialString_eq dst args s t h
  · exact inlineBytes_eq dst args s t h

end RegScript.NanoBase.Symbolic.Frame
