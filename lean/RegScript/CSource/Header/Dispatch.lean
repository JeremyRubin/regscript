import RegScript.CSource.Header.Packed
import RegScript.CSource.Clang.Declarations
import RegScript.CSource.Header.Operands
import RegScript.CSource.Header.Calls

namespace RegScript.CSource.HeaderDispatch
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall
open HeaderOperand (Inputs number)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Fields where
  shift : Nat
  mask : Nat
  marker : Inputs → Bool
  isRepeat : Nat → Bool
  isPolicy : Nat → Bool
  cost : Nat
  firstBank : Nat
  lastBank : Nat

private def family : Expr → Option (Nat → Bool)
  | .op cmp "int" op (.convert .integral "unsigned int" (.enumVal name)) => do
    guard (word "op" op)
    let value ← match name with
      | "OP_REPEAT" => some (cEnumValue! "OP_REPEAT")
      | "OP_POLICY" => some (cEnumValue! "OP_POLICY")
      | _ => none
    compareCode cmp value
  | _ => none

private def markerTest : Stmt → Option Expr
  | .branch test (.ret (.convert .integral "Outcome" (.enumVal "SUCCESS_MARKER"))) .absent => some test
  | _ => none

/-- Scan mode bypasses both operations. Failed debit returns before
the machine's dispatch count can be incremented. -/
private def charge : Stmt → Option Nat
  | .branch (.unary "!" "int" flag) (.block [check,
      .eval (.unary "++" "uint32_t" (.dot "dispatches" "uint32_t" (.arrow "result" "RsResult" p)))]) .absent => do
    let .unary "!" "int" (.call "_Bool"
        (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
        [m,.convert .integral "size_t" n]) ← HeaderOutcome.reject check | none
    guard (scan flag && machine m && machine p)
    number n
  | _ => none

private def predicate (name : String) : Expr → Bool
  | .call "_Bool" (.convert .function "_Bool (*)(unsigned int)" (.fn fn "_Bool (unsigned int)")) [k] =>
    fn == name && kindArg k
  | _ => false

private def banks : Expr → Option (Nat × Nat)
  | .op "&&" "int" (.op ">=" "int" (.convert .integral "int" a) lo)
      (.op "<=" "int" (.convert .integral "int" b) hi) => do
    guard (byte "kind" a && byte "kind" b)
    return (← number lo,← number hi)
  | _ => none

def decode (a : HeaderArms.Arms) (packed : PackedArms.Arms) : Option Fields := do
  let (shift,mask) ← HeaderOperand.parts a.split
  let .op "&&" "int" (.unary "!" "int" (.load (.arrow "deques" "Deques *" m))) early ←
    markerTest a.early | none
  guard (machine m)
  let marker ← HeaderOperand.marker early
  let isRepeat ← family a.repeatTest
  let isPolicy ← family a.policyTest
  let (lo,hi) ← banks packed.bankTest
  let .op "&&" "int" dst (.convert .integral "int" test) ← markerTest a.zero | none
  guard (word "dst" dst && predicate "requires_zero_destination" test && kindIs "P_IF" a.ifTest)
  return ⟨shift,mask,marker,isRepeat,isPolicy,← charge a.charge,lo,hi⟩

def fields := (decode HeaderArms.arms PackedArms.arms).get (by rfl)

theorem decoded : decode HeaderArms.arms PackedArms.arms = some fields := (Option.some_get _).symm

theorem split_eq (h : UInt8) :
    (h.toNat >>> fields.shift,h.toNat &&& fields.mask) = (h.toNat / 16,h.toNat % 16) := by
  have table : ∀ i : Fin 256,
      (i.val >>> fields.shift,i.val &&& fields.mask) = (i.val / 16,i.val % 16) := by decide +kernel
  exact table ⟨h.toNat,h.toNat_lt⟩

theorem repeat_eq (op : Nat) : fields.isRepeat op = (op == 5) := by rfl

theorem policy_eq (op : Nat) : fields.isPolicy op = (op == 11) := by rfl

theorem marker_eq (s : Inputs) :
    fields.marker s = (s.op == 2 || s.op == 8 || s.op == 15 ||
      (s.op == s.repeatOp && s.dst != 0) || s.header == 0xcf) := by rfl

/-- The execution arm increments dispatches only after a successful
debit. The scan arm bypasses this block entirely. -/
def Fields.paid (p : Fields) (debit : Nat → σ → Option σ) (dispatch : σ → σ) (s : σ) : Option σ := do
  let t ← debit p.cost s
  return dispatch t

theorem paid_eq (debit : Nat → σ → Option σ) (dispatch : σ → σ) (s : σ) :
    fields.paid debit dispatch s = (debit 1 s).map dispatch := by
  have unit : fields.cost = 1 := rfl
  rw [Fields.paid,unit]
  cases debit 1 s <;> rfl

end RegScript.CSource.HeaderDispatch
