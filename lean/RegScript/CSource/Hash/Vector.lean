import RegScript.CSource.Hash.Operands
import RegScript.CSource.Value.Segments
import RegScript.HashSource
import RegScript.CSourceCompute
import RegScript.Base

namespace RegScript.CSource.HashVector
open ValueOperand HashOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def sum : Tree → Bool
  | .node "CompoundAssignOperator +=:size_t" [acc,.node "ImplicitCastExpr LValueToRValue:size_t" [
      .node "MemberExpr .len:const size_t" [.node "ArraySubscriptExpr:const RsSpan" [ptr,i]]]] =>
    variableRef "n" "size_t" acc && load "const RsSpan *" (param "parts" "const RsSpan *") ptr &&
      loaded "i" "size_t" i
  | _ => false

def total : Tree → Option Nat
  | .node "FunctionDecl static total_length:size_t (const RsSpan *, size_t)" [
      .node "ParmVarDecl parts:const RsSpan *" [],.node "ParmVarDecl count:size_t" [],
      .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl n:size_t" [init]],loop,
        .node "ReturnStmt" [n]]] => do
    let bound := load "size_t" (param "count" "size_t")
    guard (sum (← counted bound loop) && loaded "n" "size_t" n)
    size init
  | _ => none

def count := loaded "count" "size_t"

def measure : Tree → Bool
  | .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(const RsSpan *, size_t)"
        [.node "DeclRefExpr FunctionDecl total_length:size_t (const RsSpan *, size_t)" []],
      .node "ImplicitCastExpr NoOp:const RsSpan *" [p],n] => table p && count n
  | _ => false

private def input : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [read,.node "BinaryOperator ==:int" [
        a,.node "IntegerLiteral 0:int" []]],.node "BinaryOperator >:int" [b,n]],parts] => do
    guard (readByte "width" read && promoted "width" a && promoted "width" b && segments parts)
    number n
  | _ => none

private def len := loaded "length" "size_t"

private def charge : Tree → Bool
  | .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, size_t)"
        [.node "DeclRefExpr FunctionDecl vector_work:size_t (size_t, size_t)" []],size,n] =>
    len size && count n
  | _ => false

private def run : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator >:int" [n,bound],pay],call] => do
    guard (len n && charge (← failedDebit pay) && count (← digest sha256 table (array "out" 32) call))
    literalSize bound
  | _ => none

structure Rules where
  maxWidth : Nat
  maxBytes : Nat

def decode (tree : Tree) : Option Rules := do
  let [.node "DeclStmt" [.node "VarDecl width:uint8_t" [],.node "VarDecl out:uint8_t[32]" []],
       .node "DeclStmt" [.node "VarDecl parts:RsSpan[64]" []],.node "DeclStmt" [.node "VarDecl count:size_t" []],
       check,.node "DeclStmt" [.node "VarDecl length:size_t" [n]],work,
       .node "UnaryOperator ++:uint32_t" [calls],tally,.node "ReturnStmt" [write]] ←
    handler "hash_vector" tree | none
  guard (measure n && field "hash_calls" calls && len (← blocks (← addBlocks tally)) &&
    extent "width" (← writeSpan (array "out" 32) write))
  return ⟨← input (← DirectoryLoop.reject check),← run (← DirectoryLoop.reject work)⟩

theorem total_ok : (total Hash.importedTotalLength).isSome = true := by rfl
theorem decoded : (decode Hash.importedHashVector).isSome = true := by rfl
def seed := (total Hash.importedTotalLength).get total_ok
def rules := (decode Hash.importedHashVector).get decoded

theorem round_trip : total (Hash.totalLength.tree false) = some seed ∧
    decode (Hash.hashVector.tree false) = some rules := by
  rw [← Hash.total_length_source, ← Hash.hash_vector_source]
  exact ⟨(Option.some_get total_ok).symm,(Option.some_get decoded).symm⟩

theorem initial : seed = 0 := by rfl
theorem limits : rules = ⟨32,1024⟩ := by rfl

def totalLength (parts : List Bytes) := parts.foldl (fun n v => n + v.length) seed

theorem total_eq (parts : List Bytes) : totalLength parts = parts.flatten.length := by
  simp [totalLength, initial, fold_length]

def price (len parts : Nat) :=
  RestrictedC.Pricing.vector.run RestrictedC.Pricing.generated fun
    | .length => len
    | .parts => parts
    | _ => 0

theorem price_eq (len parts : Nat) : price len parts = VM.blocks len + VM.units parts := by
  rfl

end RegScript.CSource.HashVector
