import RegScript.Verifier.Programs.PolicySpec
import RegScript.CSource.Policy.Operands
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.ScriptEncode
open PolicyOperand ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def bits := load "uint64_t" (param "bits" "uint64_t")
private def negative := loaded "negative" "_Bool"
private def mag := loaded "magnitude" "uint64_t"
private def count := loaded "n" "size_t"

private def sign : Tree → Option WordABI
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator !=:int" [
      .node tag [x,mask],z]] => do
    let abi ← signBit mask
    let ty := signType abi
    guard (bits x && tag == "BinaryOperator &:" ++ ty && (← castLiteral ty z) == 0)
    return abi
  | _ => none

private def absolute : Tree → Option Unit
  | .node "ConditionalOperator:uint64_t" [.node "ImplicitCastExpr IntegralCast:int" [test],
      .node "BinaryOperator -:uint64_t" [z,x],y] => do
    guard (negative test && bits x && bits y && (← castLiteral "uint64_t" z) == 0)
  | _ => none

private def buffer : Tree → Option Tree
  | .node "ArraySubscriptExpr:uint8_t" [ptr,idx] => do
    guard (load "uint8_t *" (param "encoded" "uint8_t *") ptr)
    return idx
  | _ => none

private def append : Tree → Option Tree
  | .node "BinaryOperator =:uint8_t" [dst,v] => do
    let .node "UnaryOperator postfix ++:size_t" [n] ← buffer dst | none
    guard (variableRef "n" "size_t" n)
    return v
  | _ => none

private def last (dst : Tree) : Option Unit := do
  let .node "BinaryOperator -:size_t" [n,one] ← buffer dst | none
  guard (count n && (← size one) == 1)

private def loop : Tree → Option Nat
  | .node "ForStmt" [.node "Empty" [],.node "Empty" [],test,
      .node "CompoundAssignOperator >>=:uint64_t" [dst,k],store] => do
    let .node "CStyleCastExpr IntegralCast:uint8_t" [x] ← append store | none
    guard (mag test && mag x && variableRef "magnitude" "uint64_t" dst)
    literal k
  | _ => none

private def finish : Tree → Option Nat
  | .node "IfStmt" [.node "BinaryOperator &&:int" [n,.node "BinaryOperator &:int" [
      .node "ImplicitCastExpr IntegralCast:int" [.node "ImplicitCastExpr LValueToRValue:uint8_t" [src]],mask]],
      store,.node "IfStmt" [test,.node "CompoundAssignOperator |= [int,int]:uint8_t" [dst,value]]] => do
    let .node "ImplicitCastExpr IntegralCast:uint8_t" [.node "ConditionalOperator:int" [
        .node "ImplicitCastExpr IntegralCast:int" [neg],high,z]] ← append store | none
    last src
    last dst
    let flag ← literal mask
    guard (count n && negative test && negative neg && (← literal high) == flag &&
      (← literal value) == flag && (← literal z) == 0)
    return flag
  | _ => none

/-- Array parameters decay to pointers. The caller supplies the buffer
bound, while the imported stores determine the required indices. -/
private def extract : Tree → Option (WordABI × ScriptEncodeSpec)
  | .node "FunctionDecl static encode_script_number:size_t (uint8_t *, uint64_t)" [
      .node "ParmVarDecl encoded:uint8_t *" [],.node "ParmVarDecl bits:uint64_t" [],
      .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl n:size_t" [init]],
        .node "DeclStmt" [.node "VarDecl negative:_Bool" [test]],
        .node "DeclStmt" [.node "VarDecl magnitude:uint64_t" [x]],run,tail,.node "ReturnStmt" [n]]] => do
    guard ((← size init) == 0 && count n)
    let abi ← sign test
    absolute x
    return (abi,⟨← loop run,← finish tail⟩)
  | _ => none

def decode := decodeWordHandler extract Policy.encodeScriptNumberHandler

theorem decoded : (decode Policy.importedEncodeScriptNumber).isSome = true := by
  obtain ⟨abi,tree⟩ := Policy.encode_script_number_source
  rw [tree]
  cases abi <;> rfl

def program := (decode Policy.importedEncodeScriptNumber).get decoded
def rules := program.2

theorem emitted : Policy.encodeScriptNumberHandler rules = Policy.encodeScriptNumber := by rfl

theorem round_trip (abi : WordABI) :
    decode (Policy.encodeScriptNumber.tree false abi) = some (abi,rules) := by
  cases abi <;> rfl

theorem decode_iff (tree : Tree) (abi : WordABI) :
    decode tree = some (abi,rules) ↔ tree = Policy.encodeScriptNumber.tree false abi :=
  decodeWordHandler.unique (round_trip abi)

theorem layout : rules = ⟨8,128⟩ := by rfl

end RegScript.CSource.ScriptEncode
