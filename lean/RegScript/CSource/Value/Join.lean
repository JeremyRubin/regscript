import RegScript.CSource.Value.Segments
import RegScript.CSource.Value.Inverse
import RegScript.Verifier.Source.Value
import RegScript.CSourceCharge

namespace RegScript.CSource.ValueConcat
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def part : Tree → Bool
  | .node "ArraySubscriptExpr:RsSpan" [parts,i] => table parts && loaded "i" "size_t" i
  | _ => false

private def advance (name : String) : Tree → Bool
  | .node "CompoundAssignOperator +=:size_t" [x,n] => variableRef name "size_t" x && length part n
  | _ => false

private def total := loaded "total" "size_t"

private def charge : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator >:int"
      [n,.node "UnaryExprOrTypeTraitExpr sizeof:unsigned long" [out]],pay] => do
    let (m,width) ← unitCall (← failedDebit pay)
    guard (total n && variableRef "out" "uint8_t[520]" out && total m)
    return width
  | _ => none

private def copy : Tree → Bool
  | .node "CompoundStmt" [.node "IfStmt" [test,.node "CallExpr:void *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:void *(*)(void *, const void *, unsigned long)"
        [.node "DeclRefExpr FunctionDecl memcpy:void *(void *, const void *, unsigned long)" []],
      .node "ImplicitCastExpr BitCast:void *" [.node "BinaryOperator +:uint8_t *" [dst,off]],
      .node "ImplicitCastExpr BitCast:const void *" [ptr],len]],inc] =>
    length part test && array "out" 520 dst && loaded "offset" "size_t" off &&
      data part ptr && length part len && advance "offset" inc
  | _ => false

private def fields (tree : Tree) : Option Value.JoinSpec := do
  let [.node "DeclStmt" [.node "VarDecl parts:RsSpan[64]" []],
       .node "DeclStmt" [.node "VarDecl out:uint8_t[520]" []],
       .node "DeclStmt" [.node "VarDecl count:size_t" [],.node "VarDecl total:size_t" [init]],
       read,measure,check,.node "DeclStmt" [.node "VarDecl offset:size_t" [off]],fill,
       .node "ReturnStmt" [write]] ← handler "join" tree | none
  let scan := counted (loaded "count" "size_t")
  guard (segments (← DirectoryLoop.reject read) && advance "total" (← scan measure) &&
    copy (← scan fill) && total (← writeSpan (array "out" 520) write))
  return ⟨← size init,← size off,← charge (← DirectoryLoop.reject check)⟩

def decode := decodeHandler fields Value.JoinSpec.handler

/-- Both initializers and the debit divisor survive regeneration,
including when the two loops start at different offsets. -/
theorem decode_iff (tree : Tree) (spec : Value.JoinSpec)
    (init : readLiteral spec.initial = some spec.initial)
    (start : readLiteral spec.start = some spec.start)
    (divisor : readLiteral spec.divisor = some spec.divisor) :
    decode tree = some spec ↔ tree = spec.handler.tree false := by
  apply ValueOperand.decode_iff
  simp only [Value.JoinSpec.handler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  let amount := (Expr.load (.var "total" sz)).tree .ullong
  change (do
    let n ← readLiteral spec.initial
    let pos ← readLiteral spec.start
    let width ← (do
      let (m,w) ← (do return (amount,← readLiteral spec.divisor))
      guard (total m)
      return w)
    return (⟨n,pos,width⟩ : Value.JoinSpec)) = _
  rw [init,start,divisor]
  rfl

theorem decoded : (decode Value.importedJoin).isSome = true := by
  rw [Value.join_source]
  rfl

def rules := (decode Value.importedJoin).get decoded

theorem round_trip : decode (Value.join.tree false) = some rules := by
  rw [← Value.join_source]
  exact (Option.some_get decoded).symm

theorem emitted : rules.handler = Value.join := by rfl

theorem initial : rules = ⟨0,0,8⟩ := by rfl

def cost (n : Nat) := (n + (rules.divisor - 1)) / rules.divisor

theorem cost_eq (n : Nat) : cost n = VM.units n := by rw [cost, initial]; rfl

theorem charged (n : Nat) (fits : n ≤ 520) :
    Charge.spanUnits .word64 n rules.divisor = cost n := by
  rw [cost_eq, initial]
  exact Charge.spanUnits_eq _ _ fits

def measure (parts : List Bytes) := parts.foldl (fun n v => n + v.length) rules.initial

theorem measure_eq (parts : List Bytes) : measure parts = parts.flatten.length := by
  simp [measure, initial, fold_length]

/-- Model the destination offset and the untouched suffix separately.
An empty span causes no access to either pointer. -/
def store (acc : Nat × Bytes) (v : Bytes) : Nat × Bytes :=
  let (i,out) := acc
  (i+v.length, if v.isEmpty then out else out.take i ++ v ++ out.drop (i+v.length))

theorem fill (parts : List Bytes) (done rest : Bytes) :
    parts.foldl store (done.length, done ++ rest) =
      (done.length + parts.flatten.length, (done ++ parts.flatten) ++ rest.drop parts.flatten.length) := by
  induction parts generalizing done rest with
  | nil => simp
  | cons v ps ih =>
    have step : store (done.length,done ++ rest) v =
        ((done ++ v).length, (done ++ v) ++ rest.drop v.length) := by
      cases v <;> simp [store]
    rw [List.foldl_cons, step, ih]
    simp [List.append_assoc, Nat.add_assoc, List.drop_drop]

/-- No byte of the preexisting array can be exposed by the final write. -/
def output (parts : List Bytes) (scratch : Bytes) : Bytes :=
  (parts.foldl store (rules.start,scratch)).2.take (measure parts)

theorem output_eq (parts : List Bytes) (scratch : Bytes) : output parts scratch = parts.flatten := by
  have h := fill parts [] scratch
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at h
  simp [output, initial, measure_eq, h]

theorem copy_bounds (before after : List Bytes) (part : Bytes)
    (fits : measure (before ++ part :: after) ≤ 520) :
    measure before + part.length ≤ 520 := by
  simp only [measure_eq, List.flatten_append, List.flatten_cons, List.length_append] at *
  omega

end RegScript.CSource.ValueConcat
