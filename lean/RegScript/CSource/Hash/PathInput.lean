import RegScript.CSource.Hash.Chain

namespace RegScript.CSource.HashPath
open ValueOperand HashOperand RestrictedC.Verifier

private def header : Tree → Bool
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [
      .node "BinaryOperator ||:int" [p,ix],m],w] =>
    readByte "p" p && readByte "ix" ix && readByte "mode" m && readByte "widths" w
  | _ => false

private def reads : Tree → Option Unit
  | .node "BinaryOperator ||:int" [.node "BinaryOperator ||:int" [a,b],
      .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
        .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(RsSpan, uint64_t *)"
          [.node "DeclRefExpr FunctionDecl read_integer:_Bool (RsSpan, uint64_t *)" []],
        x,.node "UnaryOperator &:uint64_t *" [i]]]] => do
    guard (maskedSource "prefix" "p" a && loaded "ix" "uint8_t" (← source "index_bytes" b) &&
      loaded "index_bytes" "RsSpan" x && variableRef "index" "uint64_t" i)
  | _ => none

private def mode (op : String) : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [.node tag [m,n]] => do
    guard (tag == "BinaryOperator " ++ op ++ ":int" && promoted "mode" m)
    match n with
    | .node "IntegerLiteral 7:int" [] => return 7
    | .node "IntegerLiteral 127:int" [] => return 127
    | _ => amount n
  | _ => none

def uint (name : String) := loaded name "unsigned int"

def unsignedLiteral : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [n] => amount n
  | _ => none

/-- The two supported LP64 targets spell UINT64_MAX differently.
The literal and the promoted shift must have the same type. -/
private def indexLimit : Tree → Option (WordABI × Nat × Nat)
  | .node "BinaryOperator >:int" [i,.node shift [.node value [],
      .node "BinaryOperator *:unsigned int" [n,.node "BinaryOperator -:unsigned int" [k,w]]]] => do
    guard (loaded "index" "uint64_t" i && uint "width" w)
    let abi ← match shift,value with
      | "BinaryOperator >>:unsigned long","IntegerLiteral 18446744073709551615:unsigned long" =>
        some WordABI.ulong
      | "BinaryOperator >>:unsigned long long","IntegerLiteral 18446744073709551615:unsigned long long" =>
        some WordABI.ullong
      | _,_ => none
    return (abi,← unsignedLiteral n,← unsignedLiteral k)
  | _ => none

private def stream (name : String) : Tree → Option Tree
  | .node "UnaryOperator !:int" [.node "CallExpr:_Bool" [
      .node "ImplicitCastExpr FunctionToPointerDecay:_Bool (*)(Reader *, size_t, RsSpan *)"
        [.node "DeclRefExpr FunctionDecl rs_take:_Bool (Reader *, size_t, RsSpan *)" []],
      .node "UnaryOperator &:Reader *" [.node "MemberExpr ->stream:Reader" [m]],n,
      .node "UnaryOperator &:RsSpan *" [dst]]] => do
    guard (DirectoryLoop.machine m && variableRef name "RsSpan" dst)
    return n
  | _ => none

private def selectNode : Tree → Option UInt8
  | .node "IfStmt" [.node "BinaryOperator ==:int" [s,n],.node "CompoundStmt" [take],
      .node "IfStmt" [test,.node "CompoundStmt" [.node "ReturnStmt" [
        .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "IntegerLiteral 0:int" []]]]]] => do
    guard (promoted "selector" s && asSize "size" (← stream "node" (← DirectoryLoop.reject take)) &&
      loaded "selector" "uint8_t" (← source "node" test))
    return (← number n).toUInt8
  | _ => none

private def siblings : Tree → Option Unit
  | .node "BinaryOperator ||:int" [.node "BinaryOperator !=:int" [len,n],read] => do
    guard (length (variableRef "node" "RsSpan") len && asSize "size" n)
    let .node "ImplicitCastExpr IntegralCast:size_t" [.node "BinaryOperator *:unsigned int" [d,s]] ←
      stream "siblings" read | none
    guard (uint "depth" d && uint "size" s)
  | _ => none

private def factor (name : String) : Tree → Option Nat
  | .node "ImplicitCastExpr IntegralCast:size_t" [.node "BinaryOperator *:unsigned int" [n,x]] => do
    guard (uint name x)
    unsignedLiteral n
  | _ => none

private def preimage : Tree → Option (Nat × Nat)
  | .node "BinaryOperator +:size_t" [.node "BinaryOperator +:size_t" [len,w],n] => do
    guard (length (variableRef "prefix" "RsSpan") len)
    return (← factor "width" w,← factor "size" n)
  | _ => none

private def pre := loaded "preimage" "size_t"
def logical := loaded "logical_blocks" "size_t"

private def tally : Tree → Bool
  | .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, unsigned int, unsigned int, unsigned int)"
        [.node "DeclRefExpr FunctionDecl path_blocks:size_t (size_t, unsigned int, unsigned int, unsigned int)" []],
      p,n,d,f] => pre p && uint "size" n && uint "depth" d && uint "leaf" f
  | _ => false

private def cost (name : String) (arg : Tree → Bool) : Tree → Bool
  | .node "CallExpr:size_t" [
      .node "ImplicitCastExpr FunctionToPointerDecay:size_t (*)(size_t, unsigned int, unsigned int)"
        [.node fn []],x,d,f] =>
    fn == "DeclRefExpr FunctionDecl " ++ name ++ ":size_t (size_t, unsigned int, unsigned int)" &&
    arg x && uint "depth" d && uint "leaf" f
  | _ => false

private def pricing := cost "declared_path_work" pre

private def pay : Tree → Option Nat
  | .node "BinaryOperator ||:int" [.node "BinaryOperator >:int" [p,n],charge] => do
    guard (pre p && loaded "work" "size_t" (← failedDebit charge))
    literalSize n
  | _ => none

def admission : List Tree → Option (WordABI × PathSpec.Input × List Tree)
  | .node "DeclStmt" [.node "VarDecl prefix:RsSpan" [],.node "VarDecl index_bytes:RsSpan" [],
        .node "VarDecl node:RsSpan" [],.node "VarDecl siblings:RsSpan" []] ::
      .node "DeclStmt" [.node "VarDecl mode:uint8_t" [],.node "VarDecl widths:uint8_t" [],
        .node "VarDecl selector:uint8_t" []] :: .node "DeclStmt" [.node "VarDecl index:uint64_t" []] ::
      .node "DeclStmt" [.node "VarDecl p:uint8_t" [],.node "VarDecl ix:uint8_t" []] ::
      fields :: .node "IfStmt" [_,_,_] :: read :: .node "DeclStmt" [.node "VarDecl width:unsigned int" [w],.node "VarDecl size:unsigned int" [n]] ::
      .node "DeclStmt" [.node "VarDecl depth:unsigned int" [d],.node "VarDecl leaf:unsigned int" [f]] ::
      check :: pick :: bulk :: .node "DeclStmt" [.node "VarDecl preimage:size_t" [p]] ::
      .node "DeclStmt" [.node "VarDecl logical_blocks:size_t" [k]] ::
      .node "DeclStmt" [.node "VarDecl work:size_t" [price]] :: charge :: rest => do
    guard (header (← DirectoryLoop.reject fields) && tally k && pricing price)
    reads (← DirectoryLoop.reject read)
    siblings (← DirectoryLoop.reject bulk)
    let (abi,index) ← indexLimit (← DirectoryLoop.reject check)
    return (abi,⟨← HashChain.unpack ">>" w,← HashChain.unpack "&" n,← mode "&" d,← mode ">>" f,
      index,← selectNode pick,← preimage p,← pay (← DirectoryLoop.reject charge)⟩,rest)
  | _ => none

end RegScript.CSource.HashPath
