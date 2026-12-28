import RegScript.Nano.Symbolic.Frame

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

abbrev Handler := Bytes → State → Paths State

def Correct (env : BVExpr.Assignment) (ctx : VM.Context) (p : Handler)
    (op : ReleaseMachine.Op Unit) : Prop :=
  ∀ args s t, Represents env ctx s t →
    Option.Rel (Represents env ctx) ((p args s).eval env)
      (do
        let (_, next) ← op.run {t with code := args}
        guard next.code.isEmpty
        return next)

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def nextByte (k : UInt8 → Handler) : Handler
  | [], _ => .reject
  | b::rest, s => k b rest s

theorem nextByte_eq {k : UInt8 → Handler} {g : UInt8 → ReleaseMachine.Op Unit}
    (step : ∀ b, Correct env ctx (k b) (g b)) :
    Correct env ctx (nextByte k) (ReleaseMachine.codeByte >>= g) := by
  intro args s t h
  cases args with
  | nil => exact .none
  | cons b rest => exact step b rest s t h

def selected (os : List Nat) (sel : UInt8) (k : Value → Handler) : Handler :=
  fun args s => match source os sel s with
  | none => .reject
  | some v => k v args s

theorem selected_eq (os : List Nat) (sel : UInt8)
    {k : Value → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ v, Correct env ctx (k v) (g (readValue env v))) :
    Correct env ctx (selected os sel k) (ReleaseMachine.source os.head? sel >>= g) := by
  intro args s t h
  have current : RepresentsCode env ctx args s {t with code := args} := {h with code := rfl}
  simp only [selected, StateT.run, bind, StateT.bind, source_eq os sel current]
  cases source os sel s with
  | none => exact .none
  | some v => exact step v args s t h

def operand (os : List Nat) (k : Value → Handler) : Handler :=
  nextByte fun sel => selected os sel k

theorem operand_eq (os : List Nat) {k : Value → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ v, Correct env ctx (k v) (g (readValue env v))) :
    Correct env ctx (operand os k)
      (ReleaseWords.operand (ReleaseMachine.effects os.head?) >>= g) := by
  unfold ReleaseWords.operand
  rw [bind_assoc]
  exact nextByte_eq fun sel => selected_eq os sel step

def put (dst : Nat) (out : Option Checked) : Handler
  | [], s => writeChecked dst out s
  | _::_, _ => .reject

theorem put_eq (dst : Nat) (out : Option Checked) (v : Option Bytes)
    (ok : out.bind (Checked.eval env) = v) :
    Correct env ctx (put dst out) (liftM v >>= ReleaseMachine.write dst) := by
  intro args s t h
  have current : RepresentsCode env ctx args s {t with code := args} := {h with code := rfl}
  have result := writeChecked_eq dst out current
  rw [ok] at result
  have step := finish args (writeChecked dst out s)
    ((liftM v >>= ReleaseMachine.write dst) {t with code := args})
    (by cases v <;> exact result)
  cases args <;> exact step

end RegScript.NanoBase.Symbolic.Frame
