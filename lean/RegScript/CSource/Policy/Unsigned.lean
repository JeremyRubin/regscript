import RegScript.CSource.Value.Inverse
import RegScript.Verifier.Source.Unsigned

namespace RegScript.CSource.UnsignedWord
open ValueOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def index := loaded "i" "size_t"
private def input := param "data" "RsSpan"
private def width := load "size_t" (param "width" "size_t")

private def reverse (bound : Tree → Bool) : Tree → Bool
  | .node "BinaryOperator -:size_t" [.node "BinaryOperator -:size_t" [n,
      .node "ImplicitCastExpr IntegralCast:size_t" [.node "IntegerLiteral 1:int" []]],i] =>
    bound n && index i
  | _ => false

/-- Both branches must select the same counter, once directly and
once counted back from the same length as the loop guard. -/
private def order (bound : Tree → Bool) : Tree → Option Bool
  | .node "ConditionalOperator:size_t" [.node "ImplicitCastExpr IntegralCast:int" [little],a,b] => do
    guard (load "_Bool" (param "little" "_Bool") little)
    if reverse bound a && index b then return true
    guard (index a && reverse bound b)
    return false
  | _ => none

private def extractRead : Tree → Option Policy.WordOrder
  | .node "FunctionDecl static read_unsigned:uint64_t (RsSpan, _Bool)" [
      .node "ParmVarDecl data:RsSpan" [],.node "ParmVarDecl little:_Bool" [],
      .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl value:uint64_t" [
        .node "ImplicitCastExpr IntegralCast:uint64_t" [.node "IntegerLiteral 0:int" []]]],
        loop,.node "ReturnStmt" [out]]] => do
    let .node "BinaryOperator =:uint64_t" [dst,.node "BinaryOperator |:uint64_t" [
        .node "BinaryOperator <<:uint64_t" [v,k],.node "ImplicitCastExpr IntegralCast:uint64_t" [byte]]] ←
      counted (length input) loop | none
    guard (variableRef "value" "uint64_t" dst && loaded "value" "uint64_t" v && loaded "value" "uint64_t" out)
    return ⟨(← readShift k).val,← order (length input) (← byteAt input byte)⟩
  | _ => none

private def extractWrite : Tree → Option Policy.WordOrder
  | .node "FunctionDecl static encode_unsigned:void (uint8_t *, uint64_t, size_t, _Bool)" [
      .node "ParmVarDecl out:uint8_t *" [],.node "ParmVarDecl value:uint64_t" [],
      .node "ParmVarDecl width:size_t" [],.node "ParmVarDecl little:_Bool" [],
      .node "CompoundStmt" [loop]] => do
    let .node "CompoundStmt" [.node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t"
        [ptr,address],.node "CStyleCastExpr IntegralCast:uint8_t" [v]],
        .node "CompoundAssignOperator >>=:uint64_t" [dst,k]] ← counted width loop | none
    let value := param "value" "uint64_t"
    guard (load "uint8_t *" (param "out" "uint8_t *") ptr && load "uint64_t" value v && value dst)
    return ⟨(← readShift k).val,← order width address⟩
  | _ => none

def read := decodeHandler extractRead Policy.readUnsignedHandler
def write := decodeHandler extractWrite Policy.encodeUnsignedHandler

theorem read_ok : (read Policy.importedReadUnsigned).isSome = true := by rfl
theorem write_ok : (write Policy.importedEncodeUnsigned).isSome = true := by rfl

def reader := (read Policy.importedReadUnsigned).get read_ok
def writer := (write Policy.importedEncodeUnsigned).get write_ok

theorem read_emitted : Policy.readUnsignedHandler reader = Policy.readUnsigned := by rfl
theorem write_emitted : Policy.encodeUnsignedHandler writer = Policy.encodeUnsigned := by rfl

theorem read_iff (tree : Tree) (p : Policy.WordOrder)
    (safe : p.shift < 64) (literal : readLiteral p.shift = some p.shift) :
    read tree = some p ↔ tree = (Policy.readUnsignedHandler p).tree false := by
  apply decodeHandler.exact_iff
  simp only [Policy.readUnsignedHandler,Program.tree,
    show (w64.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  obtain ⟨k,rev⟩ := p
  change k < 64 at safe
  have hit := readShift_tree ⟨k,safe⟩ literal
  suffices (do return (⟨(← readShift ((Expr.num k i).tree .ullong)).val,rev⟩ : Policy.WordOrder)) =
      some ⟨k,rev⟩ by cases rev <;> exact this
  simp only [hit,bind,pure,Option.bind_some]

theorem write_iff (tree : Tree) (p : Policy.WordOrder)
    (safe : p.shift < 64) (literal : readLiteral p.shift = some p.shift) :
    write tree = some p ↔ tree = (Policy.encodeUnsignedHandler p).tree false := by
  apply decodeHandler.exact_iff
  simp only [Policy.encodeUnsignedHandler,Program.tree,
    show ("void".toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  obtain ⟨k,rev⟩ := p
  change k < 64 at safe
  have hit := readShift_tree ⟨k,safe⟩ literal
  suffices (do return (⟨(← readShift ((Expr.num k i).tree .ullong)).val,rev⟩ : Policy.WordOrder)) =
      some ⟨k,rev⟩ by cases rev <;> exact this
  simp only [hit,bind,pure,Option.bind_some]

theorem read_layout : reader = ⟨8,true⟩ := by rfl
theorem write_layout : writer = ⟨8,false⟩ := by rfl

end RegScript.CSource.UnsignedWord
