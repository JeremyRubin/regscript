import RegScript.CSource.Clang.Equality
import RegScript.CSource.Hash.Operands
import RegScript.CSource.Value.Segments
import RegScript.Verifier.Source.Hash

namespace RegScript.CSource.ChainInputs
open ValueOperand HashOperand RestrictedC.Verifier

/-- The witness width is read before the common node width is computed.
Recover its mask independently, as well as both uses of the digit base. -/
structure Rules where
  witness : UInt8
  mask : Nat
  inlineLimit : Nat
  first : UInt8
  last : UInt8
  offset : UInt8

private def reads : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [a,b],e],w] =>
    readByte "src" a && readByte "digit" b && readByte "end" e && readByte "widths" w
  | _ => false

private def take : Tree → Option Nat
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],
      .node "UnaryOperator &:Reader *" [.node "MemberExpr ->stream:Reader" [m]],
      .node "ImplicitCastExpr IntegralCast:size_t" [.node "BinaryOperator +:int" [
        .node "IntegerLiteral 1:int" [], .node "BinaryOperator &:int" [w,k]]],
      .node "UnaryOperator &:RsSpan *" [dst]]] => do
    guard (DirectoryLoop.machine m && promoted "widths" w && variableRef "state" "RsSpan" dst)
    amount k
  | _ => none

private def state : Tree → Option (UInt8 × Nat × Nat)
  | .node "IfStmt" [.node "BinaryOperator ==:int" [src,marker], .node "CompoundStmt" [yes],
      .node "CompoundStmt" [no]] => do
    let .node "BinaryOperator ||:int" [read, .node "BinaryOperator >:int" [len,limit]] ←
      DirectoryLoop.reject no | none
    guard (promoted "src" src && loaded "src" "uint8_t" (← source "state" read) &&
      length (variableRef "state" "RsSpan") len)
    return ((← number marker).toUInt8, ← take (← DirectoryLoop.reject yes), ← literalSize limit)
  | _ => none

private def ordinal : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "MemberExpr ->ordinal:uint8_t" [m]] =>
    DirectoryLoop.machine m
  | _ => false

private def selector : Tree → Option UInt8
  | .node "IntegerLiteral 49:int" [] => some 49
  | t => (number t).map Nat.toUInt8

private def indexed : Tree → Option UInt8
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "UnaryOperator !:int" [.node "ImplicitCastExpr LValueToRValue:_Bool" [
        .node "MemberExpr ->in_loop:_Bool" [m]]], read],
      .node "BinaryOperator >=:int" [.node "ImplicitCastExpr IntegralCast:size_t" [idx],len]] => do
    let .node "ImplicitCastExpr IntegralCast:uint8_t" [.node "BinaryOperator -:int" [digit,base]] ←
      source "start_bytes" read | none
    guard (DirectoryLoop.machine m && promoted "digit" digit && ordinal idx &&
      length (variableRef "start_bytes" "RsSpan") len)
    selector base
  | _ => none

private def assign : Tree → Option Unit
  | .node "BinaryOperator =:uint64_t" [out,.node "ImplicitCastExpr IntegralCast:uint64_t" [v]] => do
    guard (variableRef "start" "uint64_t" out &&
      ordinal (← byteAt (variableRef "start_bytes" "RsSpan") v))
  | _ => none

private def workspace : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:RsWorkspace *" [.node "MemberExpr ->w:RsWorkspace *" [m]] =>
    DirectoryLoop.machine m
  | _ => false

private def external : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:const RsExternalCells *" [
      .node "MemberExpr ->external:const RsExternalCells *" [w]] => workspace w
  | _ => false

/-- A fetched register can be released only after copying the selected
byte. No prefix read can intervene between selection and release. -/
private def release : Tree → Bool
  | .node "IfStmt" [test,.node "CallExpr:void" [
      .node "ImplicitCastExpr LValueToRValue:void (*)(RsWorkspace *)" [
        .node "MemberExpr ->release_reads:void (*const)(RsWorkspace *)" [cells]],w]] =>
    external test && external cells && workspace w
  | _ => false

private def scalar : Tree → Option Unit
  | .node "BinaryOperator ||:int" [read,.node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(RsSpan, uint64_t *)"
        [.node "DeclRefExpr FunctionDecl read_integer:_Bool (RsSpan, uint64_t *)" []],
      v,.node "UnaryOperator &:uint64_t *" [out]]]] => do
    guard (loaded "digit" "uint8_t" (← source "start_bytes" read) && loaded "start_bytes" "RsSpan" v &&
      variableRef "start" "uint64_t" out)
  | _ => none

private def start : Tree → Option (UInt8 × UInt8 × UInt8)
  | .node "IfStmt" [.node "BinaryOperator &&:int" [
      .node "BinaryOperator >=:int" [a,lo],.node "BinaryOperator <=:int" [b,hi]],
      .node "CompoundStmt" [check,copy,drop], .node "CompoundStmt" [other]] => do
    guard (promoted "digit" a && promoted "digit" b && release drop)
    let base ← indexed (← DirectoryLoop.reject check)
    assign copy
    scalar (← DirectoryLoop.reject other)
    return (← selector lo, ← selector hi, base)
  | _ => none

private def vector : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, Reader *, RsSpan *, size_t *, unsigned int)"
        [.node "DeclRefExpr FunctionDecl rs_segment_list:_Bool (Machine *, Reader *, RsSpan *, size_t *, unsigned int)" []],
      m,r,parts,.node "UnaryOperator &:size_t *" [n],k]] =>
    DirectoryLoop.machine m && DirectoryLoop.reader r && ValueOperand.table parts &&
      variableRef "count" "size_t" n && widened "selectors" k
  | _ => false

def extract : List Tree → Option Rules
  | [.node "DeclStmt" [.node "VarDecl src:uint8_t" [],.node "VarDecl digit:uint8_t" []],
      header,.node "DeclStmt" [.node "VarDecl selectors:uint8_t" []],normalize,
      stateRead,startRead,parts] => do
    guard (normalize.same ((ExtensionOps.chainInputs[3]).tree .ullong false))
    guard (reads (← DirectoryLoop.reject header) && vector (← DirectoryLoop.reject parts))
    let (marker,mask,limit) ← state stateRead
    let (lo,hi,base) ← start startRead
    return ⟨marker,mask,limit,lo,hi,base⟩
  | _ => none

def decode (tree : Tree) : Option Rules := do
  let body ← handler "chain" tree
  extract ((body.drop 4).take 7)

theorem decoded : (decode Hash.importedChain).isSome = true := by rfl
def rules := (decode Hash.importedChain).get decoded

theorem layout : rules = ⟨0xff,31,32,0x31,0x3f,0x31⟩ := by rfl

end RegScript.CSource.ChainInputs
