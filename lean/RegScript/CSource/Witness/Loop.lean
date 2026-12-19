import RegScript.CSourceVerifierInput

/-! The physical-size loop of verify_input. Decode the typed statements
into an executable iteration. A failure to decode has no semantics.
Within the iteration, none is the actual early return false. -/
namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Span where
  length : Nat
  present : Bool

structure State where
  index : Nat
  span : Span
  transmitted : Option Nat
  physical : Nat
  n : Nat

abbrev Expr := State → Nat

private def test (n : Nat) := n != 0

private def sizeType : Nat := 2^64

private def expression : Tree → Option Expr
  | .node "IntegerLiteral 0:int" [] => some fun _ => 0
  | .node "IntegerLiteral 1:int" [] | .node "IntegerLiteral 1:unsigned int" [] => some fun _ => 1
  | .node "IntegerLiteral 3:unsigned int" [] => some fun _ => 3
  | .node "IntegerLiteral 5:unsigned int" [] => some fun _ => 5
  | .node "IntegerLiteral 253:int" [] => some fun _ => 253
  | .node "IntegerLiteral 65535:int" [] => some fun _ => 65535
  | .node "DeclRefExpr EnumConstantDecl RS_MAX_WITNESS:int" [] =>
    some fun _ => maxWitness
  | .node "ImplicitCastExpr LValueToRValue:const uint32_t *"
      [.node "DeclRefExpr ParmVarDecl remaining_ticks:const uint32_t *" []] =>
    some fun s => s.transmitted.isSome.toNat
  | .node "ImplicitCastExpr LValueToRValue:size_t"
      [.node "DeclRefExpr ParmVarDecl physical_program_bytes:size_t" []] =>
    some fun s => s.transmitted.getD 0
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl i:size_t" []] =>
    some State.index
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl n:size_t" []] =>
    some State.n
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl physical:size_t" []] =>
    some State.physical
  | .node "ImplicitCastExpr LValueToRValue:const uint8_t *"
      [.node "MemberExpr .data:const uint8_t *const"
        [.node "ArraySubscriptExpr:const RsSpan"
          [.node "ImplicitCastExpr LValueToRValue:const RsSpan *"
            [.node "DeclRefExpr ParmVarDecl items:const RsSpan *" []],
           .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl i:size_t" []]]]] =>
    some fun s => s.span.present.toNat
  | .node "ImplicitCastExpr IntegralCast:size_t" [x] => expression x
  | .node "UnaryOperator !:int" [x] => do
    let a ← expression x
    return fun s => (!test (a s)).toNat
  | .node "BinaryOperator &&:int" [x,y] => do
    let a ← expression x
    let b ← expression y
    return fun s => (test (a s) && test (b s)).toNat
  | .node "BinaryOperator ||:int" [x,y] => do
    let a ← expression x
    let b ← expression y
    return fun s => (test (a s) || test (b s)).toNat
  | .node "BinaryOperator ==:int" [x,y] => do
    let a ← expression x
    let b ← expression y
    return fun s => (a s == b s).toNat
  | .node "BinaryOperator <:int" [x,y] => do
    let a ← expression x
    let b ← expression y
    return fun s => (decide (a s < b s)).toNat
  | .node "BinaryOperator <=:int" [x,y] => do
    let a ← expression x
    let b ← expression y
    return fun s => (decide (a s ≤ b s)).toNat
  | .node "BinaryOperator >:int" [x,y] => do
    let a ← expression x
    let b ← expression y
    return fun s => (decide (a s > b s)).toNat
  | .node "BinaryOperator +:size_t" [x,y] => do
    let a ← expression x
    let b ← expression y
    return fun s => (a s + b s) % sizeType
  | .node "ConditionalOperator:unsigned int" [c,x,y] => do
    let cond ← expression c
    let a ← expression x
    let b ← expression y
    return fun s => if test (cond s) then a s else b s
  | _ => none

abbrev Statement := State → Option State

private def command : Tree → Option Statement
  | .node "IfStmt" [c,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
      [.node "IntegerLiteral 0:int" []]]] => do
    let cond ← expression c
    return fun s => if test (cond s) then none else some s
  | .node "IfStmt" [c,.node "BinaryOperator =:size_t"
      [.node "DeclRefExpr VarDecl n:size_t" [], x]] => do
    let cond ← expression c
    let rhs ← expression x
    return fun s => some (if test (cond s) then {s with n := rhs s} else s)
  | .node "CompoundAssignOperator +=:size_t" [.node "DeclRefExpr VarDecl physical:size_t" [],x] => do
    let rhs ← expression x
    return fun s => some {s with physical := (s.physical + rhs s) % sizeType}
  | _ => none

/-- Only admit the ascending unit-stride loop, reading the current
span's length at the beginning of every iteration. -/
def decode : Tree → Option (List Statement)
  | .node "ForStmt" [
      .node "DeclStmt" [.node "VarDecl i:size_t" [.node "ImplicitCastExpr IntegralCast:size_t"
        [.node "IntegerLiteral 0:int" []]]], .node "Empty" [],
      .node "BinaryOperator <:int" [
        .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl i:size_t" []],
        .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr ParmVarDecl count:size_t" []]],
      .node "UnaryOperator ++:size_t" [.node "DeclRefExpr VarDecl i:size_t" []],
      .node "CompoundStmt" (.node "DeclStmt" [.node "VarDecl n:size_t"
        [.node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:const size_t"
          [.node "ArraySubscriptExpr:const RsSpan"
            [.node "ImplicitCastExpr LValueToRValue:const RsSpan *"
              [.node "DeclRefExpr ParmVarDecl items:const RsSpan *" []],
             .node "ImplicitCastExpr LValueToRValue:size_t"
              [.node "DeclRefExpr VarDecl i:size_t" []]]]]]] :: rest)] =>
    rest.mapM command
  | _ => none

def iteration (body : List Statement) (s : State) : Option Nat :=
  (body.foldlM (fun state (step : Statement) => step state) {s with n := s.span.length}).map State.physical

def loop (body : List Statement) (transmitted : Option Nat) : Nat → Nat → List Span → Option Nat
  | _, physical, [] => some physical
  | i, physical, span :: spans => do
    let next ← iteration body ⟨i,span,transmitted,physical,0⟩
    loop body transmitted (i+1) next spans

end RegScript.CSource.Witness
