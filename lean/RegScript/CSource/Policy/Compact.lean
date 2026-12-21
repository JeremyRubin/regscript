import RegScript.CSource.Policy.BoundaryCalls

namespace RegScript.CSource.WordCompact
open WordCall PolicyOperand ValueOperand

private def wide : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:uint64_t" [
      .node "IntegerLiteral 4294967295:unsigned int" []] => some 4294967295
  | _ => none

def load32 (stmt : Tree) : Option Nat := do
  let (pay,get,v) ← loadCalls "P_LOAD32" stmt
  guard ((← size (← debit pay)) == 1 && read (fun n => number n == some 1) v)
  size (← PolicyOperand.take stream "input" get)

def loadCompact (stmt : Tree) : Option Nat := do
  let (get,pay,v) ← loadCalls "P_LOADCOMPACT" stmt
  let (x,k) ← surcharge (← debit pay)
  guard (PolicyOperand.compact stream "value" get && value v && value x)
  wide k

private def tag : Tree → Option Tree
  | .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [
      p,.node "IntegerLiteral 0:int" []],v] => do
    guard (out p)
    return v
  | _ => none

private def small (n byte : Tree) : Option Unit := do
  let .node "CStyleCastExpr IntegralCast:uint8_t" [v] ← tag byte | none
  guard (value v && (← size (← storeSize n)) == 1)

private def widths : Tree → Option (Nat × Nat)
  | .node "ImplicitCastExpr IntegralCast:size_t" [.node "ConditionalOperator:int" [
      .node "BinaryOperator <=:int" [x,a],.node "IntegerLiteral 3:int" [],
      .node "ConditionalOperator:int" [.node "BinaryOperator <=:int" [y,b],
        .node "IntegerLiteral 5:int" [],.node "IntegerLiteral 9:int" []]]] => do
    guard (value x && value y)
    return (← castLiteral "uint64_t" a,← wide b)
  | _ => none

private def marker : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:uint8_t" [.node "ConditionalOperator:int" [
      .node "BinaryOperator ==:int" [x,a],k,
      .node "ConditionalOperator:int" [.node "BinaryOperator ==:int" [y,b],
        .node "IntegerLiteral 254:int" [],.node "IntegerLiteral 255:int" []]]] => do
    guard (count x && count y && (← size a) == 3 && (← castLiteral "size_t" b) == 5)
    literal k
  | _ => none

private def payload (stmt : Tree) : Option Unit := do
  let (.node "BinaryOperator +:uint8_t *" [p,off],.node "BinaryOperator -:size_t" [n,k],order) ←
    encoded stmt | none
  guard (out p && count n && (← number off) == 1 && (← size k) == 1 && (← number order) == 1)

/-- The first tag must also be the threshold for switching from a
one-byte encoding to an explicit little-endian payload. -/
private def choose : Tree → Option (Nat × Nat × Nat)
  | .node "IfStmt" [.node "BinaryOperator <:int" [v,n],.node "CompoundStmt" [one,byte],
      .node "CompoundStmt" [set,store,write]] => do
    small one byte
    let (short,large) ← widths (← storeSize set)
    let first ← marker (← tag store)
    guard (value v && (← castLiteral "uint64_t" n) == first)
    payload write
    return (first,short,large)
  | _ => none

def pack : Tree → Option (Nat × Nat × Nat × Nat)
  | .node "IfStmt" [test,.node "CompoundStmt" [check,set,encode,ret]] => do
    let w ← width "!=" (← DirectoryLoop.reject check)
    guard (isKind "==" "P_PACKCOMPACT" test && readInto (fun n => number n == some 0) set)
    let (charge,write) ← paid ret
    let (n,k) ← unitCall charge
    guard (count n && w == k && count (← writeSpan out write))
    return (w,← choose encode)
  | _ => none

end RegScript.CSource.WordCompact
