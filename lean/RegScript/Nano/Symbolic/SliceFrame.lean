import RegScript.Nano.Symbolic.Public
import RegScript.Nano.Symbolic.Slice

namespace RegScript.NanoBase.Symbolic.Slice
open ShaMessage Std.Tactic.BVDecide ReleaseSliceFields Frame

def handler (program : Bytes) (form : Form) (os : List Nat) (dst : Nat) : Handler :=
  span (size form) fun raw =>
  decoded (decode form raw) fun f =>
  decoded (f.offset os.head?) fun start =>
  ensure (0 < f.width ∧ f.width ≤ 520) <|
    let body := lastStep (execute program os dst start f)
    if f.program then charge (VM.units f.width) body
    else ensure (f.width ≤ 255) (charge (VM.units f.width.toUInt8.toNat) body)

theorem handler_eq (program : Bytes) (form : Form) (os : List Nat) (dst : Nat)
    (env : BVExpr.Assignment) (ctx : VM.Context) :
    Correct env ctx (handler program form os dst)
      (ReleaseMachine.slice false program form os.head? dst) := by
  simp only [handler, ReleaseMachine.slice, CSource.ReleaseEffects.takeCode_eq,
    CSource.ReleaseEffects.choose_eq, ReleaseMachine.effects, Bool.false_eq_true, ↓reduceIte]
  refine span_eq _ fun raw => decoded_eq _ fun f => decoded_eq _ fun start =>
    ensure_eq _ fun _ => ?_
  split
  · rename_i prog
    apply charge_eq
    apply lastStep_eq
    intro args s t h
    have result := execute_eq program os dst start f h
    rw [if_pos prog] at result
    simp only [guard]
    split <;> rename_i bound <;> simp only [bound, ↓reduceIte] at result <;> exact result
  · rename_i scalar
    refine ensure_eq _ fun _ => charge_eq _ ?_
    apply lastStep_eq
    intro args s t h
    simpa only [if_neg scalar, mapped, lifted] using execute_eq program os dst start f h

end RegScript.NanoBase.Symbolic.Slice
