import RegScript.CSource.Walk.Calls

namespace RegScript.CSource.Walk
open DirectoryLoop (machine)

private def reader : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Reader *" [.node "DeclRefExpr VarDecl r:Reader *" []] => true
  | _ => false

def frameArg : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:Frame *" [.node "DeclRefExpr VarDecl f:Frame *" []] => true
  | _ => false

def position : Tree → Bool
  | .node "MemberExpr ->pos:size_t" [r] => reader r
  | _ => false

def limit : Tree → Bool
  | .node "MemberExpr .len:size_t" [.node "MemberExpr ->bytes:RsSpan" [r]] => reader r
  | _ => false

def counter (field : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [.node member [s]] =>
    member == "MemberExpr ->" ++ field ++ ":unsigned int" && stateArg s
  | _ => false

def top (field : String) : Tree → Bool
  | .node "BinaryOperator -:unsigned int" [count,.node "ImplicitCastExpr IntegralCast:unsigned int"
      [.node "IntegerLiteral 1:int" []]] => counter field count
  | _ => false

def frameWord (field : String) : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node member [f]] =>
    member == "MemberExpr ->" ++ field ++ ":uint32_t" && frameArg f
  | _ => false

private def offset : Tree → Bool
  | .node "ImplicitCastExpr LValueToRValue:uint32_t" [.node "MemberExpr ->offset:uint32_t" [q]] =>
    layoutArg q
  | _ => false

/-- Match both ends of the half-open body interval and the promotion of
the byte length before subtraction from the 32-bit resume position. -/
private def interval : Tree → Tree → Bool
  | .node "BinaryOperator >=:int" [a,.node "BinaryOperator -:uint32_t" [x,
      .node "ImplicitCastExpr IntegralCast:uint32_t" [.node "ImplicitCastExpr LValueToRValue:uint8_t"
        [.node "MemberExpr ->repeat_len:uint8_t" [f]]]]],
    .node "BinaryOperator <:int" [b,y] =>
    offset a && frameWord "resume" x && frameArg f && offset b && frameWord "resume" y
  | _,_ => false

private def falseArm : Tree → Tree → Bool
  | .node "ImplicitCastExpr IntegralCast:int" [flag],
    .node "BinaryOperator <:int" [.node "ImplicitCastExpr LValueToRValue:size_t" [p],
      .node "ImplicitCastExpr IntegralCast:size_t" [x]] =>
    scanArg flag && position p && frameWord "resume" x
  | _,_ => false

/-- The helper gets the top ordinal's address and the same machine and
reader as the header. It can change the frame before the next test. -/
private def repeatCall : Tree → Bool
  | .node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Frame *, uint8_t *, Machine *, Reader *)"
        [.node "DeclRefExpr FunctionDecl next_repeat:_Bool (Frame *, uint8_t *, Machine *, Reader *)" []],
      f,.node "UnaryOperator &:uint8_t *" [.node "ArraySubscriptExpr:uint8_t" [
        .node "ImplicitCastExpr ArrayToPointerDecay:uint8_t *"
          [.node "MemberExpr ->ordinals:uint8_t[4]" [s]],index]],m,r] =>
    frameArg f && stateArg s && top "loops" index && machine m && reader r
  | _ => false

def stepTest : Tree → Option Step.Test
  | .node "BinaryOperator !=:int" [.node "ImplicitCastExpr LValueToRValue:size_t" [p],
      .node "ImplicitCastExpr LValueToRValue:size_t" [n]] => do
    guard (position p && limit n)
    return .hasHeader
  | .node "UnaryOperator !:int" [x] =>
    if counter "depth" x then some .empty else if scanArg x then some .execute else none
  | .node "ImplicitCastExpr LValueToRValue:uint16_t" [.node "MemberExpr ->visits_left:uint16_t" [f]] => do
    guard (frameArg f)
    return .visits
  | .node "BinaryOperator &&:int" [x,y] =>
    if interval x y then some .target else if falseArm x y then some .falseArm else none
  | x => if layoutArg x then some .layout else if repeatCall x then some .again else none

end RegScript.CSource.Walk
