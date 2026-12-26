import RegScript.CSource.Value.Inverse
import RegScript.CSource.Hash.Operands
import RegScript.CSource.Value.Segments
import RegScript.Verifier.Source.Hash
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

private def extractTotal : Tree → Option Nat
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
    guard (len n && charge (← failedDebit pay) && count (← digest table (array "out" 32) call))
    literalSize bound
  | _ => none

structure Rules where
  maxBytes : Nat

private def extract (tree : Tree) : Option Rules := do
  let [.node "DeclStmt" [.node "VarDecl width:uint8_t" [],.node "VarDecl out:uint8_t[32]" []],
       .node "DeclStmt" [.node "VarDecl parts:RsSpan[64]" []],.node "DeclStmt" [.node "VarDecl count:size_t" []],
       .node "DeclStmt" [.node "VarDecl selectors:uint8_t" []],_,.node "DeclStmt" [.node "VarDecl length:size_t" [n]],work,
       .node "UnaryOperator ++:uint32_t" [calls],tally,.node "ReturnStmt" [write]] ←
    handler "hash_vector" tree | none
  guard (measure n && field "hash_calls" calls && len (← blocks (← addBlocks tally)) &&
    extent "width" (← writeSpan (array "out" 32) write))
  return ⟨← run (← DirectoryLoop.reject work)⟩

def total := decodeHandler extractTotal Hash.totalLengthHandler

def Rules.handler (p : Rules) := Hash.hashVectorHandler p.maxBytes
def decode := decodeHandler extract Rules.handler

theorem total_iff (tree : Tree) (seed : Nat) (literal : readLiteral seed = some seed) :
    total tree = some seed ↔ tree = (Hash.totalLengthHandler seed).tree false := by
  apply decodeHandler.exact_iff
  simp only [Hash.totalLengthHandler,Program.tree,
    show (sz.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change readLiteral seed = _
  exact literal

theorem decode_iff (tree : Tree) (spec : Rules)
    (bytes : amount ((Expr.num spec.maxBytes i).tree .ullong) = some spec.maxBytes) :
    decode tree = some spec ↔ tree = spec.handler.tree false := by
  apply decodeHandler.exact_iff
  simp only [Rules.handler,Hash.hashVectorHandler,Program.tree,
    show (b.toList.getLast? == some '*') = false from rfl,Bool.false_eq_true,↓reduceIte]
  change (do return (⟨← amount ((Expr.num spec.maxBytes i).tree .ullong)⟩ : Rules)) = _
  simp only [bytes,bind,pure,Option.bind_some]

theorem total_ok : (total Hash.importedTotalLength).isSome = true := by rfl
theorem decoded : (decode Hash.importedHashVector).isSome = true := by rfl
def seed := (total Hash.importedTotalLength).get total_ok
def rules := (decode Hash.importedHashVector).get decoded

theorem total_emitted : Hash.totalLengthHandler seed = Hash.totalLength := by rfl
theorem emitted : rules.handler = Hash.hashVector := by rfl

theorem round_trip : total (Hash.totalLength.tree false) = some seed ∧
    decode (Hash.hashVector.tree false) = some rules := by
  rw [← Hash.total_length_source, ← Hash.hash_vector_source]
  exact ⟨(Option.some_get total_ok).symm,(Option.some_get decoded).symm⟩

theorem initial : seed = 0 := by rfl
theorem limits : rules = ⟨1024⟩ := by rfl

def totalLength (parts : List Bytes) := parts.foldl (fun n v => n + v.length) seed

theorem total_eq (parts : List Bytes) : totalLength parts = parts.flatten.length := by
  simp [totalLength, initial, fold_length]

end RegScript.CSource.HashVector
