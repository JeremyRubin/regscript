import RegScript.CSource.Batch.Code
import RegScript.CSource.Batch.Projection
import RegScript.CSource.Directory.Loop

namespace RegScript.CSource.DequeBanks
open DirectoryLoop
open BatchDecode (integer integer_eq)
open RestrictedC.Verifier.Batch (importedLayout InitialCount DirectoryRules arenaBytes valueBytes arrayFlag)

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

structure Plan where
  initialBytes : Nat
  arrayFlag : Nat
  widthRanges : Nat
  valueBytes : Nat
  lengthBytes : Nat
  arenaBytes : Nat
  arrayCount : InitialCount
  dequeCount : InitialCount

private def localValue (name ty : String) : Tree → Bool
  | .node cast [.node variableName []] =>
    cast == "ImplicitCastExpr LValueToRValue:" ++ ty &&
      variableName == "DeclRefExpr VarDecl " ++ name ++ ":" ++ ty
  | _ => false

private def d := localValue "d" "Deques *"
private def array := localValue "array" "_Bool"
private def code := localValue "code" "uint32_t"
private def cap := localValue "cap" "uint32_t"
private def width := localValue "width" "unsigned int"
private def stride := localValue "stride" "unsigned int"

private def output : Tree → Bool
  | .node "UnaryOperator *:unsigned int" [.node "ImplicitCastExpr LValueToRValue:unsigned int *"
      [.node "DeclRefExpr ParmVarDecl size:unsigned int *" []]] => true
  | _ => false

private def used : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [x] => output x
  | _ => false

private def funding : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, unsigned int *, uint32_t *)"
        [.node "DeclRefExpr FunctionDecl read_deque_header:_Bool (Reader *, unsigned int *, uint32_t *)" []],r,
      .node "UnaryOperator &:unsigned int *" [.node "DeclRefExpr VarDecl count:unsigned int" []],
      .node "UnaryOperator &:uint32_t *" [.node "DeclRefExpr VarDecl contribution:uint32_t" []]]],debit] =>
    reader r && debitCount "unsigned int" debit
  | _ => false

private def pair : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [a,b],.node "UnaryOperator !:int" [n]] =>
    readWord "code" a && readWord "cap" b && cap n
  | _ => false

/-- Require the subtraction to use exactly the flag from the comparison. -/
private def flag : Tree → Tree → Option Nat
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator >=:int" [x,
      .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "DeclRefExpr EnumConstantDecl RS_ARRAY_FLAG:int" []]]],
    .node "IfStmt" [a,.node "CompoundAssignOperator -=:uint32_t" [.node "DeclRefExpr VarDecl code:uint32_t" [],
      .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "DeclRefExpr EnumConstantDecl RS_ARRAY_FLAG:int" []]]] => do
    guard (code x && array a)
    return RestrictedC.Verifier.Batch.arrayFlag
  | _, _ => none

private def ranges : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "UnaryOperator !:int" [x],
      .node "BinaryOperator >:int" [y,.node "ImplicitCastExpr IntegralCast:uint32_t"
        [.node "BinaryOperator *:int" [n,.node "DeclRefExpr EnumConstantDecl RS_VALUE_BYTES:int" []]]]] => do
    guard (code x && code y)
    Tree.literal "int" n
  | _ => none

private def isVariable : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [x] => localValue "variable" "_Bool" x
  | _ => false

private def dimensions : Tree → Tree → Tree → Option (Nat × Nat)
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator >:int" [x,
      .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "DeclRefExpr EnumConstantDecl RS_VALUE_BYTES:int" []]]],
    .node "ConditionalOperator:uint32_t" [v,.node "BinaryOperator -:uint32_t" [y,
      .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "DeclRefExpr EnumConstantDecl RS_VALUE_BYTES:int" []]],z],
    .node "ConditionalOperator:unsigned int" [w,.node "BinaryOperator +:unsigned int"
      [a,.node "ImplicitCastExpr IntegralCast:unsigned int" [n]],b] => do
    guard (code x && code y && code z && isVariable v && isVariable w && width a && width b)
    return (RestrictedC.Verifier.Batch.valueBytes,← Tree.literal "int" n)
  | _, _, _ => none

private def space : Tree → Option Nat
  | .node "BinaryOperator >:int" [c,.node "BinaryOperator /:unsigned int" [
      .node "BinaryOperator -:unsigned int" [.node "ImplicitCastExpr IntegralCast:unsigned int"
        [.node "DeclRefExpr EnumConstantDecl RS_DEQUE_BYTES:int" []],base],step]] => do
    guard (cap c && used base && stride step)
    return RestrictedC.Verifier.Batch.arenaBytes
  | _ => none

private def occupancy : Tree → Option InitialCount
  | .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "IntegerLiteral 0:int" []] => some .empty
  | x => if cap x then some .capacity else none

/-- Check every field in Clang's struct order, including the implicit
zero for the ring head. Both count arms refer to the current bank. -/
private def store : Tree → Option (InitialCount × InitialCount)
  | .node "BinaryOperator =:DequeBank" [
      .node "ArraySubscriptExpr:DequeBank" [.node "ImplicitCastExpr ArrayToPointerDecay:DequeBank *"
        [.node "MemberExpr ->banks:DequeBank[64]" [p]],i],
      .node "ImplicitCastExpr LValueToRValue:DequeBank" [.node "CompoundLiteralExpr:DequeBank"
        [.node "InitListExpr:DequeBank" [base,c,.node "ImplicitValueInitExpr:uint32_t" [],
          .node "ConditionalOperator:uint32_t" [.node "ImplicitCastExpr IntegralCast:int" [a],yes,no],
          w,s]]]] => do
    guard (d p && index i && used base && cap c && array a && width w && stride s)
    return (← occupancy yes,← occupancy no)
  | _ => none

private def advance : Tree → Tree → Bool
  | .node "IfStmt" [a,.node "BinaryOperator =:_Bool" [.node "MemberExpr ->has_arrays:_Bool" [p],
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []]]],
    .node "CompoundAssignOperator +=:unsigned int" [dest,.node "BinaryOperator *:unsigned int" [c,s]] =>
    array a && d p && output dest && cap c && stride s
  | _, _ => false

private def iteration (initial : Nat) : List Tree → Option Plan
  | [.node "DeclStmt" [.node "VarDecl code:uint32_t" [],.node "VarDecl cap:uint32_t" []],read,
     .node "DeclStmt" [.node "VarDecl array:_Bool" [test]],adjust,valid,
     .node "DeclStmt" [.node "VarDecl variable:_Bool" [vary]],
     .node "DeclStmt" [.node "VarDecl width:unsigned int" [w]],
     .node "DeclStmt" [.node "VarDecl stride:unsigned int" [s]],room,write,mark,update] => do
    guard (pair (← reject read) && advance mark update)
    let (valueBytes,lengthBytes) ← dimensions vary w s
    let (arrayCount,dequeCount) ← store write
    return ⟨initial,← flag test adjust,← ranges (← reject valid),valueBytes,lengthBytes,
      ← space (← reject room),arrayCount,dequeCount⟩
  | _ => none

def decode : Tree → Option Plan
  | .node "FunctionDecl static deque_layout:_Bool (Machine *, Reader *, unsigned int *)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],
      .node "ParmVarDecl size:unsigned int *" [],.node "CompoundStmt" [
        .node "DeclStmt" [.node "VarDecl d:Deques *" [.node "ImplicitCastExpr LValueToRValue:Deques *"
          [.node "MemberExpr ->deques:Deques *" [m]]]],
        .node "DeclStmt" [.node "VarDecl count:unsigned int" []],
        .node "DeclStmt" [.node "VarDecl contribution:uint32_t" []],check,
        .node "BinaryOperator =:unsigned int" [.node "MemberExpr ->count:unsigned int" [p],n],
        .node "BinaryOperator =:unsigned int" [dest,.node "ImplicitCastExpr IntegralCast:unsigned int" [init]],
        loop,.node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool"
          [.node "IntegerLiteral 1:int" []]]]] => do
    guard (machine m && funding (← reject check) && d p && count "unsigned int" n && output dest)
    iteration (← Tree.literal "int" init) (← counted "unsigned int" loop)
  | _ => none

private def extracted (p : DirectoryRules) : Option Plan := do
  let initial ← integer p.initialBytes
  let (value,header) ← (do return (valueBytes,← integer p.lengthBytes) : Option (Nat × Nat))
  let ranges ← integer p.widthRanges
  return ⟨initial,arrayFlag,ranges,value,header,arenaBytes,p.arrayCount,p.dequeCount⟩

/-- At the release bank count, recover arbitrary header sizes, width
ranges and both initial occupancies from the emitted layout loop. -/
theorem decode_layout (p : DirectoryRules) (banks : p.banks = 64) :
    decode (p.layout.tree false) = some
      ⟨p.initialBytes,arrayFlag,p.widthRanges,valueBytes,p.lengthBytes,
       arenaBytes,p.arrayCount,p.dequeCount⟩ := by
  have project : decode (p.layout.tree false) = extracted p := by
    rcases p with ⟨count,_,_,_,_,arrays,deques,_,_⟩
    dsimp only at banks
    subst count
    cases arrays <;> cases deques <;> check_batch_projection
  rw [project]
  simp [extracted, integer_eq]

theorem decoded : (decode importedLayout).isSome = true := by rfl

theorem resolved : Dispatch.Resolves "deque_layout" importedLayout := BatchCode.row ⟨5,by decide⟩

def plan := resolved.select decode decoded

theorem round_trip :
    decode (RestrictedC.Verifier.Batch.directory.layout.tree false) = some plan := by
  rw [← RestrictedC.Verifier.Batch.deque_layout_source,plan,resolved.select_ok]

end RegScript.CSource.DequeBanks
