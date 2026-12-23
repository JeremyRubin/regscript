import RegScript.CSourceTree
import RegScript.OperandPrograms

namespace RegScript.RestrictedC
open CSource (Tree)

private def readValue (ty : String) (x : Tree) : Tree := .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [x]
private def cast (ty : String) (x : Tree) : Tree := .node ("ImplicitCastExpr IntegralCast:" ++ ty) [x]
private def literal (n : Nat) : Tree := .node s!"IntegerLiteral {n}:int" []
private def arg (name ty : String) := readValue ty (.node s!"DeclRefExpr ParmVarDecl {name}:{ty}" [])
private def machine := arg "m" "Machine *"
private def out := arg "out" "RsSpan *"
private def selector := arg "selector" "uint8_t"
private def promoted := cast "int" selector

private def call (name signature : String) (args : List Tree) : Tree :=
  .node "CallExpr:_Bool" (.node s!"ImplicitCastExpr FunctionToPointerDecay:_Bool (*)({signature})" [
    .node s!"DeclRefExpr FunctionDecl {name}:_Bool ({signature})" []] :: args)

private def ret (v : Nat) : Tree :=
  .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [literal v]]

private def array (name : String) (n : Nat) (values : List Tree) : Tree :=
  .node "DeclStmt" [.node s!"VarDecl static {name}:const uint8_t[{n}]" [
    .node s!"InitListExpr:const uint8_t[{n}]" values]]

private def pointer (name : String) (n : Nat) : Tree :=
  .node "ImplicitCastExpr ArrayToPointerDecay:const uint8_t *" [
    .node s!"DeclRefExpr VarDecl {name}:const uint8_t[{n}]" []]

private def inRange (lo hi : Nat) : Tree :=
  .node "BinaryOperator &&:int" [.node "BinaryOperator >=:int" [promoted, literal lo],
                               .node "BinaryOperator <=:int" [promoted, literal hi]]

private def storeSpan (data len : Tree) : Tree :=
  .node "BinaryOperator =:RsSpan" [.node "UnaryOperator *:RsSpan" [out],
    readValue "RsSpan" (.node "CompoundLiteralExpr:RsSpan" [.node "InitListExpr:RsSpan" [data, len]])]

private def SourceRule.tree (p : SourceProgram) (size32 : Bool) (rule : SourceRule) (next : Tree) : Tree :=
  let one := cast "size_t" (literal 1)
  match rule with
  | .small lo hi =>
    let data := Tree.node "BinaryOperator +:const uint8_t *" [
      pointer "small" p.small.length, .node "BinaryOperator -:int" [promoted, literal lo]]
    .node "IfStmt" [inRange lo hi, storeSpan data one, next]
  | .zeros lo hi =>
    let flat := Tree.node "BinaryOperator -:unsigned int" [
      cast "unsigned int" selector, .node s!"IntegerLiteral {lo}:unsigned int" []]
    let deques := readValue "Deques *" (.node "MemberExpr ->deques:Deques *" [machine])
    let length := readValue "uint16_t" (.node "ArraySubscriptExpr:const uint16_t" [
      .node "ImplicitCastExpr ArrayToPointerDecay:const uint16_t *" [
        .node "DeclRefExpr VarDecl lengths:const uint16_t[16]" []],
      .node "BinaryOperator &:int" [promoted, literal 15]])
    let len := Tree.node "ConditionalOperator:unsigned int" [deques, cast "unsigned int" length, flat]
    .node "IfStmt" [inRange lo hi,
      storeSpan (pointer "zeros" p.zeros) (if size32 then len else cast "size_t" len), next]
  | .ordinal n =>
    let flag := readValue "_Bool" (.node "MemberExpr ->in_loop:_Bool" [machine])
    let ord := Tree.node "ImplicitCastExpr NoOp:const uint8_t *" [
      .node "UnaryOperator &:uint8_t *" [.node "MemberExpr ->ordinal:uint8_t" [machine]]]
    .node "IfStmt" [.node "BinaryOperator &&:int" [
      .node "BinaryOperator ==:int" [promoted, literal n], cast "int" flag], storeSpan ord one, next]
  | .bank lo hi =>
    let deques := readValue "Deques *" (.node "MemberExpr ->deques:Deques *" [machine])
    .node "IfStmt" [.node "BinaryOperator &&:int" [inRange lo hi, deques],
      .node "ReturnStmt" [call "deque_source" "Machine *, uint8_t, RsSpan *" [machine, selector, out]],
      next]

def SourceProgram.tree (p : SourceProgram) (size32 : Bool) : Tree :=
  .node "FunctionDecl rs_source:_Bool (Machine *, uint8_t, RsSpan *)" [
    .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl selector:uint8_t" [],
    .node "ParmVarDecl out:RsSpan *" [], .node "CompoundStmt" [
      array "small" p.small.length (p.small.map fun b => cast "uint8_t" (literal b.toNat)),
      array "zeros" p.zeros [.node "ArrayFiller" [
        .node "ImplicitValueInitExpr:const uint8_t" [], cast "uint8_t" (literal 0)]],
      .node "DeclStmt" [.node "VarDecl static lengths:const uint16_t[16]" [
        .node "InitListExpr:const uint16_t[16]" (zeroLengths.map fun n => cast "uint16_t" (literal n))]],
      .node "IfStmt" [.node "BinaryOperator <:int" [
        promoted, .node "DeclRefExpr EnumConstantDecl RS_REGISTERS:int" []],
        .node "ReturnStmt" [call "read_cell" "Machine *, unsigned int, RsSpan *" [
          machine, cast "unsigned int" selector, out]]],
      p.rules.foldr (SourceRule.tree p size32) (ret 0), ret 1]]

private def OperandStep.expr : OperandStep α → Tree
  | .read => call "rs_byte" "Reader *, uint8_t *" [
      arg "r" "Reader *", .node "UnaryOperator &:uint8_t *" [.node "DeclRefExpr VarDecl selector:uint8_t" []]]
  | .resolve tag =>
    let value := readValue "uint8_t" (.node "DeclRefExpr VarDecl selector:uint8_t" [])
    .node "BinaryOperator &&:int" [cast "int" tag.expr,
      cast "int" (call "rs_source" "Machine *, uint8_t, RsSpan *" [machine, value, out])]

def OperandStep.tree (op : OperandStep .span) : Tree :=
  .node "FunctionDecl rs_operand:_Bool (Machine *, Reader *, RsSpan *)" [
    .node "ParmVarDecl m:Machine *" [], .node "ParmVarDecl r:Reader *" [],
    .node "ParmVarDecl out:RsSpan *" [], .node "CompoundStmt" [
      .node "DeclStmt" [.node "VarDecl selector:uint8_t" []],
      .node "ReturnStmt" [.node "ImplicitCastExpr IntegralToBoolean:_Bool" [op.expr]]]]

private def site : Tree := .node "MemberExpr ->cached_position:uint32_t" [machine]
private def position := readValue "uint32_t" (.node "DeclRefExpr VarDecl position:uint32_t" [])

def SiteWrite.tree : SiteWrite → Tree
  | .setPosition => .node "BinaryOperator =:uint32_t" [site, position]
  | .setFlags n => .node "BinaryOperator =:uint8_t" [
      .node "MemberExpr ->cached_flags:uint8_t" [machine], cast "uint8_t" (literal n.toNat)]

def selectSiteTree (ops : List SiteWrite) : Tree :=
  .node "IfStmt" [
    .node "BinaryOperator !=:int" [readValue "uint32_t" site, position],
    .node "CompoundStmt" (ops.map SiteWrite.tree)]

end RegScript.RestrictedC
