import RegScript.CSourceVerifierInput

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Check

abbrev Buffer := List UInt8
abbrev Authenticate := Buffer → Buffer → Option Buffer → Bool

structure Locals where
  count : Nat
  code : Buffer
  control : Buffer
  annex : Option Buffer
  physical : Nat
  ticks : Option UInt32
  declared : Option Bool := none

/-- Distinguish a missing annex (zero span) from an invalid reference. -/
private def span (s : Locals) : Tree → Option (Option Buffer)
  | .node "DeclRefExpr VarDecl program:RsSpan" [] => some (some s.code)
  | .node "DeclRefExpr VarDecl control:RsSpan" [] => some (some s.control)
  | .node "DeclRefExpr VarDecl annex:RsSpan" [] => some s.annex
  | _ => none

private def literal : Tree → Option Nat
  | .node "IntegerLiteral 0:int" [] => some 0
  | .node "IntegerLiteral 1:int" [] => some 1
  | .node "IntegerLiteral 2:int" [] => some 2
  | .node "IntegerLiteral 3:int" [] => some 3
  | .node "IntegerLiteral 4:int" [] => some 4
  | .node "IntegerLiteral 8:int" [] => some 8
  | .node "IntegerLiteral 16:int" [] => some 16
  | .node "IntegerLiteral 32:int" [] => some 32
  | .node "IntegerLiteral 80:int" [] => some 80
  | .node "IntegerLiteral 128:int" [] => some 128
  | .node "DeclRefExpr EnumConstantDecl RS_FLAT_LEAF_VERSION:int" [] => some flatLeaf
  | .node "DeclRefExpr EnumConstantDecl RS_ROUTINE_LEAF_VERSION:int" [] => some routineLeaf
  | .node "DeclRefExpr EnumConstantDecl RS_REGISTER_LEAF_VERSION:int" [] => some declaredLeaf
  | .node "DeclRefExpr EnumConstantDecl RS_TICKS_PER_CU:int" [] => some ticksPerCU
  | .node "DeclRefExpr EnumConstantDecl RS_BLOCK_COMPUTE_LIMIT:int" [] => some blockLimit
  | _ => none

def item (items : List Buffer) : Tree → Option Buffer
  | .node "ImplicitCastExpr LValueToRValue:RsSpan" [.node "ArraySubscriptExpr:const RsSpan"
      [.node "ImplicitCastExpr LValueToRValue:const RsSpan *"
        [.node "DeclRefExpr ParmVarDecl items:const RsSpan *" []],i]] => do
    items[(← literal i)]?
  | _ => none

private def signed (n : Nat) : Option Nat :=
  if n < 2^31 then some n else none

/-- Checked nonnegative int operations, LP64 unsigned arithmetic and
partial loads. Dereferencing null or indexing an empty span is stuck. -/
def number (s : Locals) : Tree → Option Nat
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr ParmVarDecl count:size_t" []] =>
    some s.count
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "DeclRefExpr VarDecl physical:size_t" []] =>
    some s.physical
  | .node "ImplicitCastExpr LValueToRValue:size_t" [.node "MemberExpr .len:size_t" [x]] => do
    return ((← span s x).getD []).length
  | .node "ImplicitCastExpr LValueToRValue:uint8_t" [.node "ArraySubscriptExpr:const uint8_t"
      [.node "ImplicitCastExpr LValueToRValue:const uint8_t *"
        [.node "MemberExpr .data:const uint8_t *" [x]],i]] => do
    let some bs ← span s x | none
    let b ← bs[(← literal i)]?
    return b.toNat
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "UnaryOperator *:const uint32_t"
      [.node "ImplicitCastExpr LValueToRValue:const uint32_t *"
        [.node "DeclRefExpr ParmVarDecl remaining_ticks:const uint32_t *" []]]] =>
    s.ticks.map UInt32.toNat
  | .node "ImplicitCastExpr IntegralCast:int" [x] => number s x
  | .node "ImplicitCastExpr IntegralCast:size_t" [x] => number s x
  | .node "ImplicitCastExpr IntegralCast:uint32_t" [x] => do return (← number s x).toUInt32.toNat
  | .node "BinaryOperator +:int" [x,y] => do signed ((← number s x) + (← number s y))
  | .node "BinaryOperator *:int" [x,y] => do signed ((← number s x) * (← number s y))
  | .node "BinaryOperator |:int" [x,y] => do return (← number s x) ||| (← number s y)
  | .node "BinaryOperator *:size_t" [x,y] => do return ((← number s x) * (← number s y)) % 2^64
  | .node "BinaryOperator %:size_t" [x,y] => do
    let den ← number s y
    if den = 0 then none else return (← number s x) % den
  | x => literal x

def argument (s : Locals) : Tree → Option (Option Buffer)
  | .node "ImplicitCastExpr LValueToRValue:RsSpan" [x] => span s x
  | _ => none

/-- Preserve the verifier and user pointers and evaluate the actual
three argument expressions at the callback site. -/
private def authenticate (s : Locals) (auth : Authenticate) : List Tree → Option Bool
  | [.node "ImplicitCastExpr LValueToRValue:_Bool (*)(void *, RsSpan, RsSpan, RsSpan)"
      [.node "MemberExpr ->authenticate:_Bool (*const)(void *, RsSpan, RsSpan, RsSpan)"
        [.node "ImplicitCastExpr LValueToRValue:const RsVerifier *"
          [.node "DeclRefExpr ParmVarDecl v:const RsVerifier *" []]]],
     .node "ImplicitCastExpr LValueToRValue:void *" [.node "MemberExpr ->user:void *const"
       [.node "ImplicitCastExpr LValueToRValue:const RsVerifier *"
         [.node "DeclRefExpr ParmVarDecl v:const RsVerifier *" []]]],p,c,a] => do
    let some code ← argument s p | none
    let some control ← argument s c | none
    return auth code control (← argument s a)
  | _ => none

def test (s : Locals) (auth : Authenticate) : Tree → Option Bool
  | .node "ImplicitCastExpr LValueToRValue:const uint32_t *"
      [.node "DeclRefExpr ParmVarDecl remaining_ticks:const uint32_t *" []] => some s.ticks.isSome
  | .node "ImplicitCastExpr LValueToRValue:_Bool" [.node "DeclRefExpr VarDecl declared:_Bool" []] =>
    s.declared
  | .node "ImplicitCastExpr IntegralToBoolean:_Bool" [x] => test s auth x
  | .node "UnaryOperator !:int" [x] => do return !(← test s auth x)
  | .node "BinaryOperator ==:int" [x,y] => do return (← number s x) == (← number s y)
  | .node "BinaryOperator !=:int" [x,y] => do return (← number s x) != (← number s y)
  | .node "BinaryOperator >:int" [x,y] => do return decide ((← number s x) > (← number s y))
  | .node "BinaryOperator &&:int" [x,y] => do
    if ← test s auth x then test s auth y else some false
  | .node "BinaryOperator ||:int" [x,y] => do
    if ← test s auth x then some true else test s auth y
  | .node "CallExpr:_Bool" args => authenticate s auth args
  | x => do return (← number s x) != 0

end Check

end RegScript.CSource.Witness
