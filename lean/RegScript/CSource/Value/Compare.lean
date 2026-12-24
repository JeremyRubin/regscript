import RegScript.CSource.Value.Calls
import RegScript.CSource.Value.Inverse
import RegScript.Verifier.Source.Value
import RegScript.Common

namespace RegScript.CSource.VerifyEqual
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def left (a : Tree) : Bool :=
  match source "left" a with
  | some (.node "CStyleCastExpr IntegralCast:uint8_t" [dst]) => destination dst
  | _ => false

private def literal : Tree → Bool
  | .node "BinaryOperator ||:int" [read,.node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],r,n,
      .node "UnaryOperator &:RsSpan *" [dst]]]] =>
    readByte "length" read && DirectoryLoop.reader r && extent "length" n &&
      variableRef "right" "RsSpan" dst
  | _ => false

private def right : Tree → Option UInt8
  | .node "IfStmt" [.node "BinaryOperator ==:int" [x,n],.node "CompoundStmt" [inlineRead],lookup] => do
    let sel ← source "right" (← DirectoryLoop.reject lookup)
    guard (promoted "selector" x && literal (← DirectoryLoop.reject inlineRead) &&
      loaded "selector" "uint8_t" sel)
    return (← number n).toUInt8
  | _ => none

private def lhs := variableRef "left" "RsSpan"
private def rhs := variableRef "right" "RsSpan"

private def len (t : Tree) : Option Value.SpanSide :=
  if length lhs t then some .left
  else if length rhs t then some .right
  else none

private def bill : Tree → Option Value.LengthChoice
  | .node "ConditionalOperator:size_t" [.node "BinaryOperator >:int" [a,b],yes,no] => do
    return ⟨← len a,← len b,← len yes,← len no⟩
  | _ => none

private def compare : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [empty],.node "UnaryOperator !:int" [
      .node "CallExpr:int" [
        .node "ImplicitCastExpr FunctionToPointerDecay:int (*)(const void *, const void *, unsigned long)"
          [.node "DeclRefExpr FunctionDecl memcmp:int (const void *, const void *, unsigned long)" []],
        .node "ImplicitCastExpr BitCast:const void *" [a],
        .node "ImplicitCastExpr BitCast:const void *" [b],n]]] =>
    length lhs empty && data lhs a && data rhs b && length lhs n
  | _ => false

private def fields (tree : Tree) : Option Value.VerifyEqualSpec := do
  let [.node "DeclStmt" [.node "VarDecl selector:uint8_t" [],.node "VarDecl length:uint8_t" []],
       .node "DeclStmt" [.node "VarDecl left:RsSpan" [],.node "VarDecl right:RsSpan" []],read,
       .node "IfStmt" [_,_,.node "IfStmt" [tag,_,select]],
       .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [
         .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [
           .node "ImplicitCastExpr IntegralCast:int" [pay],.node "BinaryOperator ==:int" [a,b]],check]]]] ←
    handler "verify_equal" tree | none
  guard (left (← DirectoryLoop.reject read) && readByte "selector" tag &&
    length lhs a && length rhs b && compare check)
  let (n,w) ← unitCall (← debit pay)
  return ⟨← right select,w,← bill n⟩

def decode := decodeHandler fields Value.VerifyEqualSpec.handler

private theorem len_tree (side : Value.SpanSide) :
    len (side.length.tree .ullong) = some side := by
  cases side <;> rfl

private theorem bill_tree (choice : Value.LengthChoice) :
    bill (choice.expr.tree .ullong) = some choice := by
  change (do
    return (⟨← len (choice.lhs.length.tree .ullong), ← len (choice.rhs.length.tree .ullong),
      ← len (choice.greater.length.tree .ullong), ← len (choice.otherwise.length.tree .ullong)⟩ :
        Value.LengthChoice)) = _
  simp only [len_tree,bind,Option.bind_some]
  rfl

/-- Every comparison and result operand can vary independently. -/
theorem decode_iff (tree : Tree) (spec : Value.VerifyEqualSpec)
    (marker : readLiteral spec.marker.toNat = some spec.marker.toNat)
    (width : readLiteral spec.width = some spec.width) :
    decode tree = some spec ↔ tree = spec.handler.tree false := by
  apply decodeHandler.exact_iff
  simp only [Value.VerifyEqualSpec.handler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do
    let (n,w) ← (do return (spec.measure.expr.tree .ullong,← readLiteral spec.width))
    let sel ← (do return (← readLiteral spec.marker.toNat).toUInt8)
    return (⟨sel,w,← bill n⟩ : Value.VerifyEqualSpec)) = _
  simp only [width,marker,bill_tree,bind,pure,Option.bind_some,Nat.toUInt8,UInt8.ofNat_toNat]

theorem decoded : (decode Value.importedVerifyEqual).isSome = true := by
  rw [Value.verify_equal_source]
  rfl

def program := (decode Value.importedVerifyEqual).get decoded

theorem round_trip : decode (Value.verifyEqual.tree false) = some program := by
  rw [← Value.verify_equal_source]
  exact (Option.some_get decoded).symm

theorem emitted : program.handler = Value.verifyEqual := by rfl

private def measured (test : Value.LengthChoice) (a b : Nat) : Nat :=
  let size : Value.SpanSide → Nat := fun side => match side with
    | .left => a
    | .right => b
  if size test.lhs > size test.rhs then size test.greater else size test.otherwise

theorem selector : program.marker = 255 := by rfl
theorem width : program.width = 8 := by rfl

theorem measured_eq (a b : Nat) : measured program.measure a b = max a b := by
  change (if a > b then a else b) = max a b
  split <;> omega

def cost (a b : Nat) := (measured program.measure a b + (program.width - 1)) / program.width

theorem cost_eq (a b : Nat) : cost a b = VM.units (max a b) := by
  rw [cost, measured_eq, width]
  rfl

def equalBytes (a b : Bytes) : Bool :=
  a.length == b.length && (a.isEmpty || a.take a.length == b.take a.length)

theorem equalBytes_eq (a b : Bytes) : equalBytes a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalBytes, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.take_length, List.isEmpty_iff]
  constructor
  · rintro ⟨n, h | h⟩
    · subst a; cases b <;> simp_all
    · rwa [n, List.take_length] at h
  · rintro rfl
    simp

end RegScript.CSource.VerifyEqual
