import RegScript.CSource.Clang.Inverse
import RegScript.CSource.Policy.Curve
import RegScript.CSource.Policy.Reader
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.Curves
open ValueOperand PolicyOperand Argument RestrictedC.Verifier

set_option maxRecDepth 8192

private def start : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr ->pos:size_t" [r]] => DirectoryLoop.reader r
  | _ => false

private def stored : Tree → Option (Tree × Tree × Tree)
  | .node "BinaryOperator =:RsCurve" [target,.node "ImplicitCastExpr LValueToRValue:RsCurve" [
      .node "CompoundLiteralExpr:RsCurve" [.node "InitListExpr:RsCurve" [id,w,desc]]]] => do
    guard (curve target)
    return (id,w,desc)
  | _ => none

private def unsignedWidth : Tree → Option Nat
  | .node "IntegerLiteral 32:unsigned int" [] => some 32
  | .node "IntegerLiteral 66:unsigned int" [] => some 66
  | .node "IntegerLiteral 6:unsigned int" [] => some 6
  | .node "IntegerLiteral 5:unsigned int" [] => some 5
  | _ => none

private def named : Tree → Option (Nat × Nat × Nat)
  | .node "IfStmt" [.node "BinaryOperator ==:int" [width,.node "IntegerLiteral 0:int" []],
      .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl id:uint64_t" []],check,save,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    let .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [read],
        .node "BinaryOperator >:int" [id,k]] ← DirectoryLoop.reject check | none
    let (.node "CStyleCastExpr IntegralCast:int" [v],.node "ConditionalOperator:unsigned int" [
        .node "BinaryOperator ==:int" [x,z],a,b],.node "ImplicitValueInitExpr:RsSpan" []) ← stored save | none
    let tag := loaded "id" "uint64_t"
    guard (promoted "width" width && compact DirectoryLoop.reader "id" read &&
      tag id && tag v && tag x && (← castLiteral "uint64_t" z) == 0)
    return (← castLiteral "uint64_t" k,← unsignedWidth a,← unsignedWidth b)
  | _ => none

private def fields := variableRef "fields" "RsSpan"
private def descriptor := loaded "descriptor" "RsSpan"

private def takeFields : Tree → Option (Nat × Nat)
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator >:int" [width,cap],.node "UnaryOperator !:int" [call]],
      .node "BinaryOperator ==:int" [leading,.node "IntegerLiteral 0:int" []]] => do
    let .node "ImplicitCastExpr IntegralCast:size_t" [.node "BinaryOperator *:unsigned int" [k,w]] ←
      PolicyOperand.take DirectoryLoop.reader "fields" call | none
    guard (promoted "width" width && widened "width" w && (← number (← promotedAt fields leading)) == 0)
    return (← literal cap,← unsignedWidth k)
  | _ => none

private def span : Tree → Option Nat
  | .node "InitListExpr:RsSpan" [.node "CallExpr:const uint8_t *" [
      .node "ImplicitCastExpr FunctionToPointerDecay:const uint8_t *(*)(Reader *, size_t)"
        [.node "DeclRefExpr FunctionDecl rs_reader_at:const uint8_t *(Reader *, size_t)" []],
      r,start], .node "BinaryOperator +:size_t" [k,n]] => do
    guard (DirectoryLoop.reader r && loaded "start" "size_t" start && length fields n)
    size k
  | _ => none

private def price : Tree → Option Nat
  | .node "BinaryOperator +:size_t" [cost,factor] => do
    let (n,w) ← unitCall cost
    guard (length (variableRef "descriptor" "RsSpan") n && w == 8)
    castLiteral "size_t" (← square "limbs" factor)
  | _ => none

private def provider : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [ptr],
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [fn,u,d]]] =>
    let domain := callback "domain" "void *, RsSpan"
    domain ptr && domain fn && user u && descriptor d
  | _ => false

private def install (save : Tree) : Option Unit := do
  let (.node "UnaryOperator -:int" [.node "IntegerLiteral 1:int" []],w,d) ← stored save | none
  guard (widened "width" w && descriptor d)

private def extractLoad : Tree → Option CurveLoadSpec
  | .node "FunctionDecl static load_curve:_Bool (Machine *, Reader *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl start:size_t" [pos]],.node "DeclStmt" [.node "VarDecl width:uint8_t" []],
        read,choice,.node "DeclStmt" [.node "VarDecl fields:RsSpan" []],check,
        .node "DeclStmt" [.node "VarDecl descriptor:RsSpan" [desc]],
        .node "DeclStmt" [.node "VarDecl limbs:size_t" [limbs]],pay,invoke,save,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []]]]] => do
    guard (start pos && readByte "width" (← DirectoryLoop.reject read))
    let (limit,a,b) ← named choice
    let (max,count) ← takeFields (← DirectoryLoop.reject check)
    let (w,unit) ← unitCall limbs
    guard ((← span desc) == 1 && extent "width" w && unit == 8 && provider (← DirectoryLoop.reject invoke))
    install save
    return ⟨limit,a,b,max,count,← price (← failedDebit (← DirectoryLoop.reject pay))⟩
  | _ => none

def decodeLoad := decodeHandler extractLoad Policy.loadCurveHandler

theorem load_decoded : (decodeLoad Policy.importedLoadCurve).isSome = true := by rfl
def loading := (decodeLoad Policy.importedLoadCurve).get load_decoded

theorem load_emitted : Policy.loadCurveHandler loading = Policy.loadCurve := by rfl

theorem load_decode_iff (tree : Tree) :
    decodeLoad tree = some loading ↔ tree = Policy.loadCurve.tree false := by
  rw [← Policy.load_curve_source]
  exact decodeHandler.unique (Option.some_get load_decoded).symm

theorem load_round_trip : decodeLoad (Policy.loadCurve.tree false) = some loading := by
  rw [← Policy.load_curve_source]
  exact (Option.some_get load_decoded).symm

theorem loading_eq : loading = ⟨1,32,66,66,6,4⟩ := by rfl

/-- A successful field read backs the leading-byte test and the entire
descriptor starting at the width byte, including that byte. -/
theorem descriptor_bounds {start stop w : Nat} (positive : 0 < w) (width : w ≤ loading.maxWidth)
    (taken : start + 1 + loading.fields * w ≤ stop) :
    0 < loading.fields * w ∧ 1 + loading.fields * w ≤ 397 ∧
    start + (1 + loading.fields * w) ≤ stop := by
  rw [loading_eq] at width taken ⊢
  dsimp only at width taken ⊢
  omega

end RegScript.CSource.Curves
