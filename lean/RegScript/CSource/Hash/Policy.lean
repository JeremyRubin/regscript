import RegScript.CSource.Value.Inverse
import RegScript.CSource.Hash.Operands
import RegScript.CSource.Hash.Digest
import RegScript.Verifier.Source.Hash
import RegScript.Policy
import RegScript.Base

namespace RegScript.CSource.PolicyHash
open ValueOperand HashOperand Digest RestrictedC.Verifier

set_option maxRecDepth 8192

private def algorithm : Tree → Option HashAlgorithm
  | .node "ImplicitCastExpr IntegralCast:RsHash" [.node decl []] =>
    match decl with
    | "DeclRefExpr EnumConstantDecl RS_SHA256:int" => some .sha256
    | "DeclRefExpr EnumConstantDecl RS_SHA1:int" => some .sha1
    | "DeclRefExpr EnumConstantDecl RS_RIPEMD160:int" => some .ripemd160
    | _ => none
  | _ => none

private def assign : Tree → Option HashAlgorithm
  | .node "BinaryOperator =:RsHash" [.node "DeclRefExpr VarDecl last:RsHash" [],v] => algorithm v
  | _ => none

private def pair : Tree → Option (Bool × HashAlgorithm)
  | .node "BinaryOperator =:RsHash" [.node "DeclRefExpr VarDecl first:RsHash" [],v] => do
    return (true,← assign v)
  | v => do return (false,← assign v)

private def label : String → Option PolicyHashSpec.Label
  | "DeclRefExpr EnumConstantDecl P_RIPEMD160:int" => some .ripemd160
  | "DeclRefExpr EnumConstantDecl P_SHA1:int" => some .sha1
  | "DeclRefExpr EnumConstantDecl P_HASH256:int" => some .hash256
  | "DeclRefExpr EnumConstantDecl P_HASH160:int" => some .hash160
  | _ => none

private def branches : List Tree → Option (List PolicyHashSpec.Arm)
  | .node "CaseStmt" [.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "ConstantExpr:int" [.node tag []]],body] :: .node "BreakStmt" [] :: rest => do
    let (both,alg) ← pair body
    return ⟨← label tag,both,alg⟩ :: (← branches rest)
  | [.node "DefaultStmt" [.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 0:int" []]]]] => some []
  | _ => none

private def isAlgorithm (name value : String) : Tree → Bool
  | .node "BinaryOperator ==:int" [.node "ImplicitCastExpr IntegralCast:unsigned int" [x],
      .node "ImplicitCastExpr IntegralCast:unsigned int" [.node decl []]] =>
    loaded name "RsHash" x && decl == "DeclRefExpr EnumConstantDecl " ++ value ++ ":int"
  | _ => false

private def frequencies : Tree → Option (Nat × Nat)
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "ConditionalOperator:int" [test,a,b]] => do
    guard (isAlgorithm "first" "RS_SHA256" test)
    return (← amount a,← amount b)
  | _ => none

private def span := param "value" "RsSpan"
private def logical := loaded "logical_blocks" "size_t"

private def extra : Tree → Option Nat
  | .node "BinaryOperator -:size_t" [.node "BinaryOperator +:size_t" [call,n],k] => do
    guard (length span (← HashOperand.blocks call) && asSize "calls" n)
    literalSize k
  | _ => none

private def ripemd : Tree → Bool
  | .node "ConditionalOperator:size_t" [test,n,.node "ImplicitCastExpr IntegralCast:size_t" [last]] =>
    isAlgorithm "first" "RS_RIPEMD160" test && logical n && isAlgorithm "last" "RS_RIPEMD160" last
  | _ => false

private def pricing : Tree → Option Nat
  | .node "BinaryOperator +:size_t" [.node "BinaryOperator +:size_t" [n,k],units] => do
    let (x,w) ← unitCall units
    guard (asSize "calls" n && logical k && loaded "ripemd_blocks" "size_t" x)
    return w
  | _ => none

private def input : Tree → Bool
  | .node "UnaryOperator &:RsSpan *" [p] => span p
  | _ => false

private def invoke (alg out : String) (stmt : Tree) : Option Unit := do
  let n ← digest (loaded alg "RsHash") input (array out 32) (← DirectoryLoop.reject stmt)
  guard ((← literalSize n) == 1)

private def inner : Tree → Option (Nat × Nat)
  | .node "IfStmt" [.node "BinaryOperator ==:int" [c,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]],
      .node "CompoundStmt" [call,store]] => do
    guard (loaded "calls" "unsigned int" c)
    invoke "first" "inner" call
    let (dst,len) ← assignSpan (array "inner" 32) store
    guard (span dst)
    return (← amount n,← literalSize len)
  | _ => none

private def width : Tree → Option Nat
  | .node "IntegerLiteral 32:unsigned int" [] => some 32
  | .node "IntegerLiteral 20:unsigned int" [] => some 20
  | _ => none

private def output : Tree → Option (Nat × Nat)
  | .node "ImplicitCastExpr IntegralCast:size_t" [.node "ConditionalOperator:unsigned int" [test,a,b]] => do
    guard (isAlgorithm "last" "RS_SHA256" test)
    return (← width a,← width b)
  | _ => none

private def extract : Tree → Option PolicyHashSpec
  | .node "FunctionDecl rs_policy_hash:_Bool (Machine *, unsigned int, RsSpan, unsigned int)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl kind:unsigned int" [],
      .node "ParmVarDecl value:RsSpan" [],.node "ParmVarDecl dst:unsigned int" [],
      .node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl first:RsHash" [init],.node "VarDecl last:RsHash" []],
        .node "SwitchStmt" [k,.node "CompoundStmt" arms],
        .node "DeclStmt" [.node "VarDecl calls:unsigned int" [c]],
        .node "DeclStmt" [.node "VarDecl logical_blocks:size_t" [n]],
        .node "DeclStmt" [.node "VarDecl out:uint8_t[32]" [],.node "VarDecl inner:uint8_t[32]" []],
        .node "DeclStmt" [.node "VarDecl ripemd_blocks:size_t" [r]],
        pay,two,final,calls,work,.node "ReturnStmt" [write]]] => do
    guard (load "unsigned int" (param "kind" "unsigned int") k && ripemd r)
    invoke "last" "out" final
    guard (loaded "calls" "unsigned int" (← addCalls calls) && logical (← addBlocks work))
    return ⟨← algorithm init,← branches arms,← frequencies c,← extra n,
      ← pricing (← failedDebit (← DirectoryLoop.reject pay)),← inner two,
      ← output (← writeSpan (array "out" 32) write)⟩
  | _ => none

def decode := decodeHandler extract Hash.policyHandler

theorem decoded : (decode Hash.importedRsPolicyHash).isSome = true := by rfl
def rules := (decode Hash.importedRsPolicyHash).get decoded

theorem emitted : Hash.policyHandler rules = Hash.rsPolicyHash := by rfl

theorem decode_iff (tree : Tree) :
    decode tree = some rules ↔ tree = Hash.rsPolicyHash.tree false := by
  rw [← Hash.rs_policy_hash_source]
  exact decodeHandler.unique (Option.some_get decoded).symm

theorem round_trip : decode (Hash.rsPolicyHash.tree false) = some rules := by
  rw [← Hash.rs_policy_hash_source]
  exact (Option.some_get decoded).symm

/-- Resolve labels through the imported enum and apply the initializer
only in arms that leave the first algorithm untouched. -/
def cases (spec : PolicyHashSpec) :=
  spec.arms.map fun a =>
    (Hash.policySelector a.label,if a.both then a.algorithm else spec.initial,a.algorithm)

def plan (op : UInt8) := ((cases rules).find? (fun b => b.1 == op.toNat)).map Prod.snd

theorem selection : cases rules = [
    (12,.ripemd160,.ripemd160),(13,.sha1,.sha1),(14,.sha256,.sha256),(15,.sha256,.ripemd160)] := by rfl

theorem costs : rules.calls = (2,1) ∧ rules.subtract = 1 ∧ rules.divisor = 4 := ⟨rfl,rfl,rfl⟩

theorem widths : rules.inner = (2,32) ∧ rules.output = (32,20) := ⟨rfl,rfl⟩

end RegScript.CSource.PolicyHash
