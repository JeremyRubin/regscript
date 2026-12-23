import RegScript.CSource.Value.Inverse
import RegScript.CSource.Value.Calls
import RegScript.Verifier.Source.Value

namespace RegScript.CSource.ValueDigits
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def reads : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [v,off],w],n] =>
    operand "value" v && readByte "offset" off && readByte "width" w && readByte "count" n
  | _ => false

private def range (name : String) : Tree → Option (Tree × Tree × Tree)
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      prev,.node "BinaryOperator <:int" [x,lo]],.node "BinaryOperator >:int" [y,hi]] => do
    guard (promoted name x && promoted name y)
    return (prev, lo, hi)
  | _ => none

private def capacity : Tree → Option Nat
  | .node "BinaryOperator >:int" [.node "BinaryOperator +:size_t" [off,
      .node "BinaryOperator *:size_t" [.node "CStyleCastExpr IntegralCast:size_t" [w],count]],
      .node "BinaryOperator *:size_t" [n,len]] => do
    guard (extent "offset" off && loaded "width" "uint8_t" w && extent "count" count &&
      length (variableRef "value" "RsSpan") len)
    size n
  | _ => none

private def checks (limits : Tree) : Tree → Option Value.DigitsSpec
  | .node "BinaryOperator ||:int" [cap,pay] => do
    let (widths,n₁,n₂) ← range "count" limits
    let (input,w₁,w₂) ← range "width" widths
    guard (reads input && extent "count" (← failedDebit pay))
    return ⟨← number w₁,← number w₂,← number n₁,← number n₂,← capacity cap⟩
  | _ => none

private def index := loaded "i" "unsigned int"

private def store : Tree → Bool
  | .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [out,dst],
      .node "CallExpr:uint8_t" [
        .node "ImplicitCastExpr FunctionToPointerDecay:uint8_t (*)(RsSpan, size_t, unsigned int)"
          [.node "DeclRefExpr FunctionDecl field:uint8_t (RsSpan, size_t, unsigned int)" []],
        v,.node "ImplicitCastExpr IntegralCast:size_t" [.node "BinaryOperator +:unsigned int"
          [off,.node "BinaryOperator *:unsigned int" [i,w]]],width]] =>
    array "result" 64 out && index dst && loaded "value" "RsSpan" v && widened "offset" off &&
      index i && widened "width" w && widened "width" width
  | _ => false

private def loop : Tree → Bool
  | .node "ForStmt" [.node "DeclStmt" [.node "VarDecl i:unsigned int" [
      .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "IntegerLiteral 0:int" []]]],
      .node "Empty" [],.node "BinaryOperator <:int" [i,n],
      .node "UnaryOperator ++:unsigned int" [.node "DeclRefExpr VarDecl i:unsigned int" []],body] =>
    index i && widened "count" n && store body
  | _ => false

private def extract (tree : Tree) : Option Value.DigitsSpec := do
  let [.node "DeclStmt" [.node "VarDecl value:RsSpan" []],
       .node "DeclStmt" [.node "VarDecl offset:uint8_t" [],.node "VarDecl width:uint8_t" [],
         .node "VarDecl count:uint8_t" [],.node "VarDecl result:uint8_t[64]" []],
       .node "IfStmt" [_,_,flat],test,fill,.node "ReturnStmt" [write]] ← handler "digits" tree | none
  guard (loop fill && extent "count" (← writeSpan (array "result" 64) write))
  checks (← DirectoryLoop.reject flat) (← DirectoryLoop.reject test)

def decode := decodeHandler extract Value.DigitsSpec.handler

theorem decode_iff (tree : Tree) (spec : Value.DigitsSpec)
    (minW : readLiteral spec.minWidth = some spec.minWidth)
    (maxW : readLiteral spec.maxWidth = some spec.maxWidth)
    (minN : readLiteral spec.minCount = some spec.minCount)
    (maxN : readLiteral spec.maxCount = some spec.maxCount)
    (bits : readLiteral spec.bits = some spec.bits) :
    decode tree = some spec ↔ tree = spec.handler.tree false := by
  apply decodeHandler.exact_iff
  simp only [Value.DigitsSpec.handler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    return (⟨← readLiteral spec.minWidth,← readLiteral spec.maxWidth,
      ← readLiteral spec.minCount,← readLiteral spec.maxCount,
      ← readLiteral spec.bits⟩ : Value.DigitsSpec)) = _
  rw [minW,maxW,minN,maxN,bits]
  rfl

theorem decoded : (decode Value.importedDigits).isSome = true := by
  rw [Value.digits_source]
  rfl

def rules := (decode Value.importedDigits).get decoded

theorem emitted : rules.handler = Value.digits := by rfl

theorem round_trip : decode (Value.digits.tree false) = some rules := by
  rw [← Value.digits_source]
  exact (Option.some_get decoded).symm

theorem bounds : rules = ⟨1,8,1,64,8⟩ := by rfl

def fits (off width count len : Nat) : Bool :=
  rules.minWidth ≤ width && width ≤ rules.maxWidth &&
    rules.minCount ≤ count && count ≤ rules.maxCount && off + width * count ≤ rules.bits * len

theorem fits_iff (off width count len : Nat) :
    fits off width count len = true ↔
      1 ≤ width ∧ width ≤ 8 ∧ 1 ≤ count ∧ count ≤ 64 ∧ off + width * count ≤ 8*len := by
  simp [fits, bounds, and_assoc]

/-- The product in the loop uses unsigned int, even on LP64. Every
successful iteration has a valid output index and a complete input field. -/
theorem access {off width count len i : Nat} (ok : fits off width count len)
    (byte : off < 256) (visit : i < count) :
    i < 64 ∧ off+i*width < 2^32 ∧ off+i*width+width ≤ 8*len := by
  obtain ⟨_,w,_,n,room⟩ := (fits_iff ..).mp ok
  have last := Nat.mul_le_mul_right width (show i+1 ≤ count from visit)
  rw [Nat.succ_mul, Nat.mul_comm count] at last
  have bound := Nat.mul_le_mul w n
  omega

end RegScript.CSource.ValueDigits
