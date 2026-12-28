import RegScript.Nano.Symbolic.Frame
import RegScript.Nano.Symbolic.Reduction
import RegScript.Nano.Symbolic.Digits

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context} {s : State} {t : ReleaseMachine.State}

private theorem lifted (v : Option α) (f : α × ReleaseMachine.State → Option ReleaseMachine.State)
    (u : ReleaseMachine.State) :
    ((liftM v : ReleaseMachine.Op α) u).bind f = v.bind (fun a => f (a,u)) := by
  cases v <;> rfl

private theorem mapped (op : ReleaseMachine.Op α) (f : α → ReleaseMachine.Op Unit)
    (u : ReleaseMachine.State) :
    ((op >>= f) u).map Prod.snd =
      (op u).bind (fun a => (f a.1 a.2).map Prod.snd) := by
  simp only [bind, StateT.bind, Option.map_bind, Function.comp_def]

theorem reduce_eq (os : List Nat) (dst : Nat) (args : Bytes) (h : Represents env ctx s t) :
    Option.Rel (Represents env ctx) ((three (Reduction.execute os dst) args s).eval env)
      (do
        let (_, next) ← (do
          let lhs ← ReleaseMachine.codeByte
          let rhs ← ReleaseMachine.codeByte
          let flags ← ReleaseMachine.codeByte
          let left ← ReleaseMachine.source os.head? lhs
          let right ← if flags.toNat < 128 then pure [] else ReleaseMachine.source os.head? rhs
          let result ← liftM (ReleaseReduction.output rhs flags left right)
          ReleaseMachine.write dst result).run {t with code := args}
        guard next.code.isEmpty
        return next) := by
  refine three_eq _ (fun lhs rhs flags => do
    let left ← ReleaseMachine.source os.head? lhs
    let right ← if flags.toNat < 128 then pure [] else ReleaseMachine.source os.head? rhs
    let result ← liftM (ReleaseReduction.output rhs flags left right)
    ReleaseMachine.write dst result) ?_ args h
  intro lhs rhs flags rest x y rel
  by_cases test : flags.toNat < 128
  · simpa only [if_pos test, pure_bind, lifted, mapped, Option.bind_some] using
      Reduction.execute_eq os dst lhs rhs flags rel
  · simpa only [if_neg test, lifted, mapped] using
      Reduction.execute_eq os dst lhs rhs flags rel

theorem digits_eq (os : List Nat) (dst : Nat) (args : Bytes) (h : Represents env ctx s t) :
    Option.Rel (Represents env ctx) ((three (Digits.execute os dst) args s).eval env)
      (do
        let (_, next) ← (do
          let hi ← ReleaseMachine.codeByte
          let lo ← ReleaseMachine.codeByte
          let offset ← ReleaseMachine.codeByte
          let f := ReleaseDigitFields.decode hi lo
          let v ← ReleaseMachine.source os.head? f.source
          let out ← liftM (Digits.output v offset.toNat f)
          ReleaseMachine.debit f.count
          ReleaseMachine.write dst out).run {t with code := args}
        guard next.code.isEmpty
        return next) := by
  refine three_eq _ (fun hi lo offset => do
    let f := ReleaseDigitFields.decode hi lo
    let v ← ReleaseMachine.source os.head? f.source
    let out ← liftM (Digits.output v offset.toNat f)
    ReleaseMachine.debit f.count
    ReleaseMachine.write dst out) ?_ args h
  intro hi lo offset rest x y rel
  simpa only [mapped, lifted, Option.bind_map, Function.comp_def] using
    Digits.execute_eq os dst hi lo offset rel

end RegScript.NanoBase.Symbolic.Frame
