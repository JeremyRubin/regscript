import RegScript.CSource.Clang.Inverse
import RegScript.Verifier.Programs.PolicySpec
import RegScript.CSource.Policy.Operands
import RegScript.Verifier.Source.Policy

namespace RegScript.CSource.PolicyBytes
open ValueOperand PolicyOperand RestrictedC.Verifier

set_option maxRecDepth 8192

private def left := variableRef "a" "RsSpan"
private def right := variableRef "b" "RsSpan"
private def len := loaded "len" "size_t"
private def index := loaded "i" "size_t"

private def store : Tree → Option Tree
  | .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [p,i],v] => do
    guard (array "result" 520 p && index i)
    return v
  | _ => none

private def reverseFrom (loop : Tree) : Option Nat := do
  let .node "BinaryOperator -:size_t" [.node "BinaryOperator -:size_t" [n,k],i] ←
    byteAt left (← store (← counted len loop)) | none
  guard (len n && index i)
  size k

private def invert (loop : Tree) : Option Unit := do
  let .node "CStyleCastExpr IntegralCast:uint8_t" [.node "UnaryOperator ~:int" [v]] ←
    store (← counted len loop) | none
  guard (index (← promotedAt left v))

private def padded (span : Tree → Bool) : Tree → Option UInt8
  | .node "ImplicitCastExpr IntegralCast:uint8_t" [.node "ConditionalOperator:int" [
      .node "BinaryOperator <:int" [i,n],v,z]] => do
    guard (index i && length span n && index (← promotedAt span v))
    return (← number z).toUInt8
  | _ => none

def _root_.RegScript.RestrictedC.Verifier.ByteOperator.run : ByteOperator → UInt8 → UInt8 → UInt8
  | .xor => (· ^^^ ·)
  | .and => (· &&& ·)
  | .or => (· ||| ·)

private def binary (name : String) (caseStmt : Tree) : Option ByteOperator := do
  let .node "ImplicitCastExpr IntegralCast:uint8_t" [.node op [x,y]] ←
    store (← arm name caseStmt) | none
  guard (promoted "x" x && promoted "y" y)
  match op with
  | "BinaryOperator ^:int" => return .xor
  | "BinaryOperator &:int" => return .and
  | "BinaryOperator |:int" => return .or
  | _ => none

private def dispatch (divisor : Nat) : Tree → Option ByteOpSpec
  | .node "IfStmt" [rev,.node "CompoundStmt" [a],.node "IfStmt" [inv,
      .node "CompoundStmt" [b],.node "CompoundStmt" [c]]] => do
    guard (isKind "==" "P_BYTEREV" rev && isKind "==" "P_INVERT" inv)
    invert b
    let .node "CompoundStmt" [.node "DeclStmt" [.node "VarDecl x:uint8_t" [x]],
        .node "DeclStmt" [.node "VarDecl y:uint8_t" [y]],.node "SwitchStmt" [k,
          .node "CompoundStmt" [u,.node "BreakStmt" [],v,.node "BreakStmt" [],
            w,.node "BreakStmt" [],other]]] ← counted len c | none
    guard (kind k && fallback other)
    return ⟨divisor,← reverseFrom a,← padded left x,← padded right y,
      ← binary "P_XOR" u,← binary "P_AND" v,← binary "P_OR" w⟩
  | _ => none

private def extract (tree : Tree) : Option ByteOpSpec := do
  let [.node "DeclStmt" [.node "VarDecl a:RsSpan" [],.node "VarDecl b:RsSpan" [
        .node "InitListExpr:RsSpan" [.node "ImplicitCastExpr NullToPointer:const uint8_t *"
          [.node "IntegerLiteral 0:int" []],.node "ImplicitValueInitExpr:size_t" []]]],
      .node "DeclStmt" [.node "VarDecl result:uint8_t[520]" []],a,b,price,
      .node "DeclStmt" [.node "VarDecl len:size_t" [.node "ConditionalOperator:size_t" [
        .node "BinaryOperator >:int" [x,y],u,v]]],run,.node "ReturnStmt" [write]] ←
    PolicyOperand.handler "byteop" tree | none
  let .node "BinaryOperator &&:int" [test,read] ← DirectoryLoop.reject b | none
  guard (operand "a" (← DirectoryLoop.reject a) && isKind "<=" "P_OR" test && operand "b" read)
  let (sum,divisor) ← unitCall (← failedDebit (← DirectoryLoop.reject price))
  let .node "BinaryOperator +:size_t" [p,q] := sum | none
  guard (length left p && length right q && length left x && length right y &&
    length left u && length right v && len (← writeSpan (array "result" 520) write))
  dispatch divisor run

def decode := decodeHandler extract Policy.byteopHandler

theorem decoded : (decode Policy.importedByteop).isSome = true := by rfl
def rules := (decode Policy.importedByteop).get decoded

theorem emitted : Policy.byteopHandler rules = Policy.byteop := by rfl

theorem decode_iff (tree : Tree) :
    decode tree = some rules ↔ tree = Policy.byteop.tree false := by
  rw [← Policy.byteop_source]
  exact decodeHandler.unique (Option.some_get decoded).symm

theorem round_trip : decode (Policy.byteop.tree false) = some rules := by
  rw [← Policy.byteop_source]
  exact (Option.some_get decoded).symm

theorem tariff : rules.divisor = 8 := by rfl
theorem reversed : rules.fromEnd = 1 := by rfl
theorem padding : rules.padA = 0 ∧ rules.padB = 0 := ⟨rfl,rfl⟩
theorem operators : rules.xor = .xor ∧ rules.and = .and ∧ rules.or = .or := ⟨rfl,rfl,rfl⟩

theorem bounds {a b i : Nat} (ha : a ≤ 520) (hb : b ≤ 520) (loop : i < max a b) :
    i < 520 ∧ (b = 0 → rules.fromEnd + i ≤ a ∧ a - rules.fromEnd - i < a) := by
  rw [reversed]
  omega

end RegScript.CSource.PolicyBytes
