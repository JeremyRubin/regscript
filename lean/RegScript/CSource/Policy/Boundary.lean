import RegScript.CSource.Clang.Inverse
import RegScript.Verifier.Programs.PolicySpec
import RegScript.CSource.Policy.Compact
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.WordBoundary
open WordCall ValueOperand PolicyOperand RestrictedC.Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private def readFormat : Tree → Option Nat
  | .node "BinaryOperator ||:int" [get,.node "BinaryOperator >:int" [f,k]] => do
    guard (readByte "format" get && promoted "format" f)
    literal k
  | _ => none

private def parse : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(RsSpan, uint64_t *)"
        [.node "DeclRefExpr FunctionDecl script_number:_Bool (RsSpan, uint64_t *)" []],
      v,.node "UnaryOperator &:uint64_t *" [x]]] =>
    load "RsSpan" input v && variableRef "value" "uint64_t" x
  | _ => false

/-- memcmp is reached only for a nonempty, equal-length span. -/
private def canonical : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator !=:int" [a,n],
      .node "BinaryOperator &&:int" [b,.node "CallExpr:int" [
        .node "ImplicitCastExpr FunctionToPointerDecay:int (*)(const void *, const void *, unsigned long)"
          [.node "DeclRefExpr FunctionDecl memcmp:int (const void *, const void *, unsigned long)" []],
        .node "ImplicitCastExpr BitCast:const void *" [p],.node "ImplicitCastExpr BitCast:const void *" [q],c]]] =>
    count a && length input n && count b && out p && data input q && count c
  | _ => false

private def unpack (w : Nat) : Tree → Option Unit
  | .node "IfStmt" [test,.node "CompoundStmt" [.node "IfStmt" [signedTest,
      .node "CompoundStmt" [fetch,encode,compare],.node "CompoundStmt" [bound,set]],ret]] => do
    guard (isKind "==" "P_UNPACK" test && format 0 signedTest && parse (← DirectoryLoop.reject fetch))
    signed encode
    guard (canonical (← DirectoryLoop.reject compare) && (← width ">" (← DirectoryLoop.reject bound)) == w &&
      readInto (format 1) set)
    let (pay,put) ← paid ret
    let (n,k) ← surcharge pay
    guard (length input n && (← size k) == w && value (← write put))
  | _ => none

private def loop : Tree → Option Nat
  | .node "ForStmt" [.node "DeclStmt" [.node "VarDecl remaining:uint64_t" [v]],.node "Empty" [],x,
      .node "CompoundAssignOperator >>=:uint64_t" [dst,n],.node "UnaryOperator ++:size_t" [k]] => do
    guard (value v && loaded "remaining" "uint64_t" x && variableRef "remaining" "uint64_t" dst &&
      variableRef "size" "size_t" k)
    literal n
  | _ => none

private def pack : Tree → Option Nat
  | .node "IfStmt" [test,.node "CompoundStmt" [encode],.node "CompoundStmt" [init,run,store]] => do
    guard (format 0 test && (← size (← storeSize init)) == 0)
    signed encode
    let (p,n,order) ← encoded store
    guard (out p && count n && format 1 order)
    loop run
  | _ => none

private def buffer : Tree → Option Nat
  | .node "VarDecl out:uint8_t[9]" [] => some 9
  | _ => none

private def extract (tree : Tree) : Option WordBoundarySpec := do
  let [.node "DeclStmt" [.node "VarDecl input:RsSpan" []],.node "DeclStmt" [.node "VarDecl value:uint64_t" []],
      .node "DeclStmt" [scratch,.node "VarDecl format:uint8_t" []],.node "DeclStmt" [.node "VarDecl size:size_t" []],
      narrow,wide,fetch,compact,flag,readWord,bound,set,writeWord,ret] ← PolicyOperand.handler "word_boundary" tree | none
  let (w,tag,short,large) ← WordCompact.pack compact
  guard ((← WordCompact.loadCompact wide) == large && operand "input" (← DirectoryLoop.reject fetch))
  unpack w readWord
  guard ((← width "!=" (← DirectoryLoop.reject bound)) == w && readInto (fun n => number n == some 0) set &&
    (← pack writeWord) == w)
  let (pay,put) ← paid ret
  let (n,k) ← surcharge pay
  guard (count n && (← size k) == w && count (← writeSpan out put))
  return ⟨← WordCompact.load32 narrow,w,short,large,tag,← readFormat (← DirectoryLoop.reject flag),← buffer scratch⟩

def decode := decodeHandler extract Policy.wordBoundaryHandler

theorem decoded : (decode Policy.importedWordBoundary).isSome = true := by rfl
def layout := (decode Policy.importedWordBoundary).get decoded

theorem emitted : Policy.wordBoundaryHandler layout = Policy.wordBoundary := by rfl

theorem decode_iff (tree : Tree) :
    decode tree = some layout ↔ tree = Policy.wordBoundary.tree false := by
  rw [← Policy.word_boundary_source]
  exact decodeHandler.unique (Option.some_get decoded).symm

theorem round_trip : decode (Policy.wordBoundary.tree false) = some layout := by
  rw [← Policy.word_boundary_source]
  exact (Option.some_get decoded).symm

theorem load_width : layout.narrow = 4 := by rfl
theorem format_limit : layout.lastFormat = 2 := by rfl
theorem parameters : layout = ⟨4,8,65535,4294967295,253,2,9⟩ := by rfl

end RegScript.CSource.WordBoundary
