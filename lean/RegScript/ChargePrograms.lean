import Std

namespace RegScript.CSource.Charge

structure Work where
  spent : UInt32
  remaining : UInt32
  deriving DecidableEq, Repr

end RegScript.CSource.Charge

namespace RegScript.RestrictedC

open CSource.Charge (Work)

/-- Keep the C order of operations even for a width other than 8.
The fixed-size and mathematical interpretations share one expression. -/
inductive SizeExpr where
  | length | width | lit (n : Nat)
  | add (l r : SizeExpr) | sub (l r : SizeExpr) | div (l r : SizeExpr)

def unitsProgram : SizeExpr := .div (.sub (.add .length .width) (.lit 1)) .width

private def SizeExpr.run [Add α] [Sub α] [Div α] (lit : Nat → α) (n width : α) : SizeExpr → α
  | .length => n
  | .width => width
  | .lit k => lit k
  | .add x y => x.run lit n width + y.run lit n width
  | .sub x y => x.run lit n width - y.run lit n width
  | .div x y => x.run lit n width / y.run lit n width

def SizeExpr.eval (expr : SizeExpr) (n width : Nat) : Nat := expr.run id n width

def SizeExpr.evalWord (expr : SizeExpr) (bits n width : Nat) : Nat :=
  let word := BitVec.ofNat bits
  (expr.run word (word n) (word width)).toNat

@[simp] theorem units_eval (n width : Nat) :
    unitsProgram.eval n width = (n + width - 1) / width := rfl

private def SizeExpr.render (prec : Nat) : SizeExpr → String
  | .length => "n"
  | .width => "width"
  | .lit n => toString n
  | .add l r =>
    let s := l.render 1 ++ " + " ++ r.render 2
    if prec > 1 then "(" ++ s ++ ")" else s
  | .sub l r =>
    let s := l.render 1 ++ " - " ++ r.render 2
    if prec > 1 then "(" ++ s ++ ")" else s
  | .div l r =>
    let s := l.render 2 ++ " / " ++ r.render 3
    if prec > 2 then "(" ++ s ++ ")" else s

def unitsC := "static inline size_t units(size_t n, size_t width) { return " ++
  unitsProgram.render 0 ++ "; }"

inductive ChargeField where | spent | remaining

def ChargeField.get : ChargeField → Work → UInt32
  | .spent, w => w.spent | .remaining, w => w.remaining

def ChargeField.set : ChargeField → Work → UInt32 → Work
  | .spent, w, n => {w with spent := n}
  | .remaining, w, n => {w with remaining := n}

inductive DebitStmt where
  | returnIfGreater (field : ChargeField) (value : Bool)
  | add (field : ChargeField)
  | sub (field : ChargeField)
  | ret (value : Bool)

def debitProgram : List DebitStmt :=
  [.returnIfGreater .remaining false, .sub .remaining, .add .spent, .ret true]

def runDebit (n : Nat) : List DebitStmt → Work → Option (Bool × Work)
  | [], _ => none
  | .ret b :: _, w => some (b, w)
  | .returnIfGreater f b :: body, w =>
    if n > (f.get w).toNat then some (b, w) else runDebit n body w
  | .add f :: body, w => runDebit n body (f.set w (f.get w + n.toUInt32))
  | .sub f :: body, w => runDebit n body (f.set w (f.get w - n.toUInt32))

private def ChargeField.render : ChargeField → String
  | .spent => "m->result.spent" | .remaining => "m->result.remaining"

private def DebitStmt.render : DebitStmt → String
  | .returnIfGreater f b => s!"    if (n > {f.render}) return {b};"
  | .add f => s!"    {f.render} += (uint32_t)n;"
  | .sub f => s!"    {f.render} -= (uint32_t)n;"
  | .ret b => s!"    return {b};"

def debitC := String.intercalate "\n" (["static inline bool debit(Machine *m, size_t n) {"] ++
  debitProgram.map DebitStmt.render ++ ["}"])

inductive RepeatTest where
  | nonempty
  | debitUnits (width : Nat)
  | andThen (left right : RepeatTest)

def repeatProgram : RepeatTest := .andThen .nonempty (.debitUnits 8)

/-- Short-circuit the debit and pass any updated counters to the next test. -/
def RepeatTest.eval (bits : Nat) (length : UInt8) : RepeatTest → Work → Option (Bool × Work)
  | .nonempty, w => some (length != 0, w)
  | .debitUnits width, w => runDebit (unitsProgram.evalWord bits length.toNat width) debitProgram w
  | .andThen a b, w => do
    let (ok, next) ← a.eval bits length w
    if ok then b.eval bits length next else some (false, next)

private def RepeatTest.render : RepeatTest → String
  | .nonempty => "length"
  | .debitUnits width => s!"debit(m, units(length, {width}))"
  | .andThen a b => a.render ++ " && " ++ b.render

def chargeRepeatC := String.intercalate "\n" ["static bool charge_repeat(Machine *m, uint8_t length)",
  "{", "    return " ++ repeatProgram.render ++ ";", "}"]

end RegScript.RestrictedC
