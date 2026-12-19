import RegScript.CSource.Frame.Operands

namespace RegScript.CSource.FrameBranch
open FrameOperand
open RestrictedC.Verifier.Walk (importedEnterBranch enterBranch)
open DirectoryLoop (reject)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Plan where
  yesFits : Nat → Nat → Bool
  noFits : Nat → Nat → Bool
  initial : Bool
  empty : Bool
  truth : UInt8
  yesEnd : UInt32 → UInt32 → UInt32
  noEnd : UInt32 → UInt32 → UInt32

private def size (name : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint64_t" [.node decl []] =>
    decl == "DeclRefExpr ParmVarDecl " ++ name ++ ":uint64_t"
  | _ => false

/-- On the unsigned-long ABI the promotion of size_t to uint64_t
is an identity, so Clang omits the conversion node. -/
private def remaining (cursor : Tree → Bool) : Tree → Bool
  | .node "BinaryOperator -:size_t" [hi,p] => load len hi && cursor p
  | _ => false

private def bound (name : String) (cursor : Tree → Bool) : Tree → Option (Nat → Nat → Bool)
  | .node op [n,rhs] => do
    guard (size name n)
    match rhs with
    | .node "ImplicitCastExpr IntegralCast:uint64_t" [r] => guard (remaining cursor r)
    | r => guard (remaining cursor r)
    match op with
    | "BinaryOperator >:int" => return fun length room => decide (length ≤ room)
    | "BinaryOperator >=:int" => return fun length room => decide (length < room)
    | _ => none
  | _ => none

private def split : Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:size_t" [x] => word "split" x
  | _ => false

private def midpoint : Tree → Bool
  | .node "BinaryOperator +:uint64_t" [.node "ImplicitCastExpr IntegralCast:uint64_t" [start],n]
  | .node "BinaryOperator +:unsigned long" [start,n] => load pos start && size "yes_size" n
  | _ => false

private def endPoint : Tree → Bool
  | .node "BinaryOperator +:uint64_t" [.node "ImplicitCastExpr IntegralCast:uint64_t" [mid],n] =>
    word "split" mid && size "no_size" n
  | _ => false

private def narrow (name : String) (expr : Tree → Bool) : Tree → Bool
  | .node "DeclStmt" [.node decl [.node "CStyleCastExpr IntegralCast:uint32_t" [x]]] =>
    decl == "VarDecl " ++ name ++ ":uint32_t" && expr x
  | _ => false

private def source : Tree → Bool
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Machine *, uint8_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_source:_Bool (Machine *, uint8_t, RsSpan *)" []],
      m,selector,.node "UnaryOperator &:RsSpan *" [.node "DeclRefExpr VarDecl condition:RsSpan" []]]] =>
    DirectoryLoop.machine m && parameter "selector" selector
  | _ => false

private def conditionLength : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:size_t"
      [.node "DeclRefExpr VarDecl condition:RsSpan" []]] => true
  | _ => false

private def badCondition : Tree → Option UInt8
  | .node "BinaryOperator ||:int" [
      .node "BinaryOperator !=:int" [n,.node "ImplicitCastExpr IntegralCast:size_t"
        [.node "IntegerLiteral 1:int" []]],
      .node "BinaryOperator !=:int" [.node "ImplicitCastExpr IntegralCast:int" [
        .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "ArraySubscriptExpr:const uint8_t" [
          .node "ImplicitCastExpr LValueToRValue:const uint8_t *" [.node "MemberExpr .data:const uint8_t *"
            [.node "DeclRefExpr VarDecl condition:RsSpan" []]],.node "IntegerLiteral 0:int" []]]],v]] => do
    guard (conditionLength n)
    return (← Walk.bit v).toNat.toUInt8
  | _ => none

private def active : Tree → Option (Bool × UInt8)
  | .node "IfStmt" [.node "UnaryOperator !:int" [flag],.node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl condition:RsSpan" []],read,
      .node "IfStmt" [.node "UnaryOperator !:int" [n],
        .node "BinaryOperator =:_Bool" [.node "DeclRefExpr VarDecl enter_true:_Bool" [],
          .node "ImplicitCastExpr IntegralToBoolean:_Bool" [empty]],check]]] => do
    guard (Walk.scanArg flag && source (← reject read) && conditionLength n)
    return (← Walk.bit empty,← badCondition (← reject check))
  | _ => none

private def selected : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:_Bool" [.node "DeclRefExpr VarDecl enter_true:_Bool" []] => true
  | _ => false

private def skip : Tree → Bool
  | .node "IfStmt" [.node "UnaryOperator !:int" [t],.node "BinaryOperator =:size_t" [p,value]] =>
    selected t && pos p && split value
  | _ => false

private def destination (x : Tree) : Option (UInt32 → UInt32 → UInt32) :=
  if word "split" x then some fun mid _ => mid
  else if word "resume" x then some fun _ stop => stop
  else none

private def saved (store : Tree) : Option Unit := do
  let (resume,.node "ImplicitValueInitExpr:uint8_t" [],.node "ImplicitValueInitExpr:uint8_t" [],
    .node "ImplicitValueInitExpr:uint16_t" []) ← assignment store | none
  guard (word "resume" resume)

def decode : Tree → Option Plan
  | .node "FunctionDecl static enter_branch:_Bool (Machine *, Reader *, Frame *, uint8_t, uint64_t, uint64_t, _Bool)" [
      .node "ParmVarDecl m:Machine *" [],.node "ParmVarDecl r:Reader *" [],.node "ParmVarDecl f:Frame *" [],
      .node "ParmVarDecl selector:uint8_t" [],.node "ParmVarDecl yes_size:uint64_t" [],
      .node "ParmVarDecl no_size:uint64_t" [],.node "ParmVarDecl scan:_Bool" [],
      .node "CompoundStmt" [first,mid,second,stop,.node "DeclStmt" [.node "VarDecl enter_true:_Bool"
        [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [init]]],exec,frame,move,limit,
        .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 1:int" []]]]] => do
    let yesFits ← bound "yes_size" (load pos) (← reject first)
    guard (narrow "split" midpoint mid)
    let noFits ← bound "no_size" split (← reject second)
    guard (narrow "resume" endPoint stop)
    let (empty,truth) ← active exec
    saved frame
    let .node "ConditionalOperator:uint32_t" [.node "ImplicitCastExpr IntegralCast:int" [t],a,b]
      ← storeLimit limit | none
    guard (skip move && selected t)
    return ⟨yesFits,noFits,← Walk.bit init,empty,truth,← destination a,← destination b⟩
  | _ => none

theorem decoded : (decode importedEnterBranch).isSome = true := by rfl
def plan := (decode importedEnterBranch).get decoded

/-- Check both Clang promotion conventions against the same imported plan. -/
theorem round_trip (abi : RestrictedC.Verifier.WordABI) :
    decode (enterBranch.tree false abi) = some plan := by cases abi <;> rfl

theorem yes_fits (n room : Nat) : plan.yesFits n room = decide (n ≤ room) := by rfl
theorem no_fits (n room : Nat) : plan.noFits n room = decide (n ≤ room) := by rfl
theorem scan_first : plan.initial = true := by rfl

def condition : List UInt8 → Option Bool
  | [] => some plan.empty
  | [x] => if x = plan.truth then some plan.initial else none
  | _ => none

theorem condition_eq (xs : List UInt8) :
    condition xs = match xs with | [] => some false | [1] => some true | _ => none := by
  have truth : plan.truth = 1 := by rfl
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => by_cases h : x = 1 <;> simp [condition,truth,h,scan_first]
    | cons => simp [condition]

def limit (takeYes : Bool) (mid stop : UInt32) : UInt32 :=
  if takeYes then plan.yesEnd mid stop else plan.noEnd mid stop

theorem limit_eq (takeYes : Bool) (mid stop : UInt32) :
    limit takeYes mid stop = if takeYes then mid else stop := by cases takeYes <;> rfl

theorem limit_size (takeYes : Bool) (mid stop : UInt32) :
    (limit takeYes mid stop).toUInt64 = if takeYes then mid.toUInt64 else stop.toUInt64 := by
  cases takeYes <;> rfl

end RegScript.CSource.FrameBranch
