import RegScript.Verifier.Programs.PolicySpec
import RegScript.CSource.Policy.Operands
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.ScriptNumber
open ValueOperand PolicyOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def span := param "v" "RsSpan"
private def len := length span
private def index := loaded "i" "size_t"
private def negative := loaded "negative" "_Bool"
private def mag := loaded "magnitude" "uint64_t"

private def admission : Tree → Option (Nat × Nat × Nat)
  | .node "BinaryOperator ||:int" [.node "BinaryOperator >:int" [a,max],
      .node "BinaryOperator &&:int" [.node "BinaryOperator ==:int" [b,n],
        .node "BinaryOperator &:int" [x,mask]]] => do
    let limit ← castLiteral "size_t" max
    guard (len a && len b && (← castLiteral "size_t" n) == limit)
    return (limit,← literal (← promotedAt span x),← literal mask)
  | _ => none

private def signTest : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator &&:int" [
      n,.node "BinaryOperator &:int" [x,mask]]] => do
    let .node "BinaryOperator -:size_t" [k,one] ← promotedAt span x | none
    guard (len n && len k && (← size one) == 1)
    literal mask
  | _ => none

private def byteMask : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "ConditionalOperator:int" [
      .node "BinaryOperator ==:int" [.node "BinaryOperator +:size_t" [i,k],n],last,full]] => do
    guard (index i && (← size k) == 1 && len n && (← literal full) == 255)
    literal last
  | _ => none

private def deposit : Tree → Option Nat
  | .node "CompoundAssignOperator |=:uint64_t" [dst,.node "BinaryOperator <<:uint64_t" [
      .node "CStyleCastExpr IntegralCast:uint64_t" [.node "BinaryOperator &:unsigned int" [
        .node "ImplicitCastExpr IntegralCast:unsigned int" [x],mask]],
      .node "BinaryOperator *:size_t" [step,i]]] => do
    guard (variableRef "magnitude" "uint64_t" dst && index (← byteAt span x) &&
      loaded "mask" "unsigned int" mask && index i)
    castLiteral "size_t" step
  | _ => none

private def scan : Tree → Option (Nat × Nat × Nat)
  | .node "ForStmt" [.node "DeclStmt" [.node "VarDecl i:size_t" [start]],.node "Empty" [],
      .node "BinaryOperator &&:int" [.node "BinaryOperator <:int" [i,n],.node "BinaryOperator <:int" [j,k]],
      .node "UnaryOperator ++:size_t" [v],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl mask:unsigned int" [mask]],step]] => do
    guard ((← size start) == 0 && index i && len n && index j && variableRef "i" "size_t" v)
    return (← castLiteral "size_t" k,← byteMask mask,← deposit step)
  | _ => none

private def overflow : Tree → Option WordABI
  | .node "BinaryOperator ||:int" [.node "BinaryOperator >:int" [x,a],
      .node "BinaryOperator &&:int" [.node "BinaryOperator ==:int" [y,b],
        .node "UnaryOperator !:int" [neg]]] => do
    guard (mag x && mag y && a.same b && negative neg)
    signBit a
  | _ => none

private def output : Tree → Option Unit
  | .node "BinaryOperator =:uint64_t" [.node "UnaryOperator *:uint64_t" [dst],
      .node "ConditionalOperator:uint64_t" [.node "ImplicitCastExpr IntegralCast:int" [neg],
        .node "BinaryOperator -:uint64_t" [z,x],y]] => do
    guard (load "uint64_t *" (param "out" "uint64_t *") dst && negative neg &&
      (← castLiteral "uint64_t" z) == 0 && mag x && mag y)
  | _ => none

/-- Both mask sites must clear exactly the bit used for the sign test,
and the optional top byte must follow the last magnitude byte. -/
private def extract : Tree → Option (WordABI × ScriptNumberSpec)
  | .node "FunctionDecl static script_number:_Bool (RsSpan, uint64_t *)" [
      .node "ParmVarDecl v:RsSpan" [],.node "ParmVarDecl out:uint64_t *" [],
      .node "CompoundStmt" [check,.node "DeclStmt" [.node "VarDecl negative:_Bool" [neg]],
        .node "DeclStmt" [.node "VarDecl magnitude:uint64_t" [z]],loop,range,write,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    let (max,idx,mask) ← admission (← DirectoryLoop.reject check)
    let sign ← signTest neg
    let (count,high,shift) ← scan loop
    guard ((← castLiteral "uint64_t" z) == 0 && idx == count && mask == high && high+1 == sign)
    let abi ← overflow (← DirectoryLoop.reject range)
    output write
    return (abi,⟨max,count,sign,shift⟩)
  | _ => none

def decode := decodeWordHandler extract Policy.scriptNumberHandler

theorem decoded : (decode Policy.importedScriptNumber).isSome = true := by
  obtain ⟨abi,tree⟩ := Policy.script_number_source
  rw [tree]
  cases abi <;> rfl

def program := (decode Policy.importedScriptNumber).get decoded
def format := program.2

theorem emitted : Policy.scriptNumberHandler format = Policy.scriptNumber := by rfl

theorem round_trip (abi : WordABI) :
    decode (Policy.scriptNumber.tree false abi) = some (abi,format) := by
  cases abi <;> rfl

theorem decode_iff (tree : Tree) (abi : WordABI) :
    decode tree = some (abi,format) ↔ tree = Policy.scriptNumber.tree false abi :=
  decodeWordHandler.unique (round_trip abi)

theorem geometry : format = ⟨9,8,128,8⟩ := by rfl

theorem bounds (n : Nat) :
    (n = format.maxWidth → format.magnitudeBytes < n) ∧
    (0 < n → n - 1 < n) ∧ (∀ i < format.magnitudeBytes, format.shift * i < 64) := by
  rw [geometry]
  dsimp only
  exact ⟨by omega, by omega, by intro i hi; omega⟩

end RegScript.CSource.ScriptNumber
