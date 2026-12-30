import RegScript.CSource.Clang.Inverse
import RegScript.CSource.Policy.Curve
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.Curves
open ValueOperand PolicyOperand Argument RestrictedC.Verifier

set_option maxRecDepth 8192

private def width := loaded "w" "size_t"
private def price := loaded "price" "size_t"
private def measured := loaded "measured" "size_t"

private def reads : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [x,y],z] =>
    operand "pk" x && operand "sig" y && operand "msg" z
  | _ => false

private def curveWidth : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:size_t" [.node "ImplicitCastExpr LValueToRValue:unsigned int"
      [.node "MemberExpr .width:unsigned int" [c]]] => curve c
  | _ => false

private def sizes : Tree → Option (Nat × Nat)
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator !=:int" [pk,w],.node "BinaryOperator !=:int" [sig,
        .node "BinaryOperator *:size_t" [k,x]]],.node "BinaryOperator !=:int" [msg,n]] => do
    guard (width w && width x && length (variableRef "pk" "RsSpan") pk &&
      length (variableRef "sig" "RsSpan") sig && length (variableRef "msg" "RsSpan") msg)
    return (← castLiteral "size_t" k,← size n)
  | _ => none

private def divisor (call : Tree) : Option Nat := do
  let (w,k) ← unitCall call
  guard (width w)
  return k

private def estimate : Tree → Option (Nat × Nat)
  | .node "BinaryOperator +:size_t" [.node "BinaryOperator *:size_t" [k,w],b] => do
    guard (width w)
    return (← castLiteral "size_t" k,← size b)
  | _ => none

private def floorPrice : Tree → Option (Nat × Nat × Nat)
  | .node "BinaryOperator +:size_t" [base,.node "BinaryOperator *:size_t" [w,
      .node "BinaryOperator +:size_t" [a,b]]] => do
    guard (width w)
    return (← castLiteral "size_t" base,← castLiteral "size_t" a,← size (← square "fixed_limbs" b))
  | _ => none

private def useLarger : Tree → Bool
  | .node "IfStmt" [.node "BinaryOperator <:int" [p,m],.node "BinaryOperator =:size_t" [dst,x]] =>
    price p && measured m && variableRef "price" "size_t" dst && measured x
  | _ => false

private def overridePrice (id : Nat) : Tree → Option Nat
  | .node "IfStmt" [.node "BinaryOperator ==:int" [.node "ImplicitCastExpr LValueToRValue:int" [
      .node "MemberExpr .id:int" [c]],n],.node "BinaryOperator =:size_t" [dst,x]] => do
    guard (curve c && (← literal n) == id && variableRef "price" "size_t" dst)
    castLiteral "size_t" x
  | _ => none

private def span (x : Tree) : Option SignatureOperand :=
  if loaded "pk" "RsSpan" x then some .key
  else if loaded "sig" "RsSpan" x then some .signature
  else if loaded "msg" "RsSpan" x then some .message
  else none

private def check := callback "schnorr" "void *, const RsCurve *, RsSpan, RsSpan, RsSpan, _Bool *"

private def result : Tree → Bool
  | .node "ConditionalOperator:int" [
      .node "BinaryOperator <:int" [dst,.node "ImplicitCastExpr IntegralCast:unsigned int"
        [.node "IntegerLiteral 14:int" []]],
      .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [
        .node "ImplicitCastExpr IntegralCast:int" [read],.node "BinaryOperator ==:int" [len,n]],
        .node "BinaryOperator ==:int" [.node "CallExpr:uint64_t" [
          .node "ImplicitCastExpr FunctionToPointerDecay:uint64_t (*)(RsSpan, _Bool)"
            [.node "DeclRefExpr FunctionDecl read_unsigned:uint64_t (RsSpan, _Bool)" []],
          expected,.node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []]],
          .node "CStyleCastExpr IntegralCast:uint64_t" [v]]],
      .node "BinaryOperator ==:int" [d,.node "BinaryOperator +:unsigned int" [
        .node "IntegerLiteral 14:unsigned int" [],.node "CStyleCastExpr IntegralCast:unsigned int" [lit]]]] =>
    destination dst && destination d &&
    (source "expected" (.node "UnaryOperator !:int" [read])).any (fun
      | .node "CStyleCastExpr IntegralCast:uint8_t" [s] => destination s
      | _ => false) &&
    length (variableRef "expected" "RsSpan") len && size n == some 8 &&
    loaded "expected" "RsSpan" expected && loaded "valid" "_Bool" v && loaded "valid" "_Bool" lit
  | _ => false

/-- Only a successful debit and a completed callback can reach the
comparison. A host failure cannot support a claimed negative verdict. -/
private def invoke : Tree → Option (SignatureOperand × SignatureOperand × SignatureOperand)
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator &&:int" [
      .node "BinaryOperator &&:int" [.node "BinaryOperator &&:int" [
        .node "ImplicitCastExpr IntegralCast:int" [pay],ptr],
        .node "ImplicitCastExpr IntegralCast:int" [.node "CallExpr:_Bool" [fn,u,
          .node "ImplicitCastExpr NoOp:const RsCurve *" [.node "UnaryOperator &:RsCurve *" [c]],
          a,b,d,.node "UnaryOperator &:_Bool *" [out]]]],comparison]] => do
    guard (price (← debit pay) && check ptr && check fn && user u && curve c &&
      variableRef "valid" "_Bool" out && result comparison)
    return (← span a,← span b,← span d)
  | _ => none

private def extractVerify (tree : Tree) : Option SchnorrSpec := do
  let [.node "DeclStmt" [.node "VarDecl pk:RsSpan" [],.node "VarDecl sig:RsSpan" [],.node "VarDecl msg:RsSpan" [],
        .node "VarDecl expected:RsSpan" []],
      .node "DeclStmt" [.node "VarDecl valid:_Bool" []],read,.node "DeclStmt" [.node "VarDecl w:size_t" [w]],
      lengths,.node "DeclStmt" [.node "VarDecl limbs:size_t" [limbs]],
      .node "DeclStmt" [.node "VarDecl price:size_t" [p]],
      .node "DeclStmt" [.node "VarDecl fixed_limbs:size_t" [fixed]],
      .node "DeclStmt" [.node "VarDecl measured:size_t" [m]],choose,secp,p521,.node "ReturnStmt" [run]] ←
    ValueOperand.handler "schnorr" tree | none
  guard (reads (← DirectoryLoop.reject read) && curveWidth w && useLarger choose)
  let (sig,msg) ← sizes (← DirectoryLoop.reject lengths)
  let (factor,bias) ← estimate (← square "limbs" p)
  let (base,scale,extra) ← floorPrice m
  let (a,b,c) ← invoke run
  return ⟨sig,msg,← divisor limbs,factor,bias,← divisor fixed,base,scale,extra,
    ← overridePrice 0 secp,← overridePrice 1 p521,a,b,c⟩

def decodeVerify := decodeHandler extractVerify Policy.schnorrHandler

theorem verify_decoded : (decodeVerify Policy.importedSchnorr).isSome = true := by rfl
def verify := (decodeVerify Policy.importedSchnorr).get verify_decoded

theorem verify_emitted : Policy.schnorrHandler verify = Policy.schnorr := by rfl

theorem verify_decode_iff (tree : Tree) :
    decodeVerify tree = some verify ↔ tree = Policy.schnorr.tree false := by
  rw [← Policy.schnorr_source]
  exact decodeHandler.unique (Option.some_get verify_decoded).symm

theorem verify_round_trip : decodeVerify (Policy.schnorr.tree false) = some verify := by
  rw [← Policy.schnorr_source]
  exact (Option.some_get verify_decoded).symm

theorem arguments : (verify.first,verify.second,verify.third) = (.key,.signature,.message) := by rfl
theorem widths : (verify.signatureFactor,verify.messageWidth) = (2,32) := by rfl
theorem prices : (verify.factor,verify.fixedBase,verify.secpPrice,verify.p521Price) = (10,199,199,2999) := by rfl
theorem verify_eq : verify = ⟨2,32,8,10,4,4,199,50,4,199,2999,.key,.signature,.message⟩ := by rfl

end RegScript.CSource.Curves
