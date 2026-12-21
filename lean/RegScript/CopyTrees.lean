import RegScript.CopyPrograms
import RegScript.CSourceTree

/-! Typed syntax of the copy schedule. Keep the conversions to libc's
pointer and count types independent of the C printer. -/
namespace RegScript.RestrictedC

open CSource (Tree)

private def ref (name : String) (ty := "unsigned int") : Tree :=
  .node ("ImplicitCastExpr LValueToRValue:" ++ ty) [
    .node ("DeclRefExpr " ++ name ++ ":" ++ ty) []]

private def dst := ref "ParmVarDecl dst" "uint8_t *"
private def src := ref "ParmVarDecl src" "const uint8_t *"
private def n := ref "ParmVarDecl n"
private def width := ref "ParmVarDecl width"
private def distance := ref "ParmVarDecl distance"
private def done := ref "VarDecl done"
private def chunk := ref "VarDecl chunk"

private def num (a : Nat) : Tree :=
  .node "ImplicitCastExpr IntegralCast:unsigned int" [.node s!"IntegerLiteral {a}:int" []]

private def copyArgs := "(uint8_t *, const uint8_t *, unsigned int, unsigned int)"

private def function (name a b : String) (body : List Tree) : Tree :=
  .node ("FunctionDecl static inline " ++ name ++ ":void " ++ copyArgs) [
    .node "ParmVarDecl dst:uint8_t *" [], .node "ParmVarDecl src:const uint8_t *" [],
    .node ("ParmVarDecl " ++ a ++ ":unsigned int") [],
    .node ("ParmVarDecl " ++ b ++ ":unsigned int") [],
    .node "CompoundStmt" body, .node "AlwaysInlineAttr" []]

private def memcpy (narrow : Bool) (target source count : Tree) : Tree :=
  let ty := if narrow then "unsigned int" else "unsigned long"
  .node "CallExpr:void *" [
    .node s!"ImplicitCastExpr FunctionToPointerDecay:void *(*)(void *, const void *, {ty})" [
      .node s!"DeclRefExpr FunctionDecl memcpy:void *(void *, const void *, {ty})" []],
    .node "ImplicitCastExpr BitCast:void *" [target],
    .node "ImplicitCastExpr BitCast:const void *" [source],
    if narrow then count else .node "ImplicitCastExpr IntegralCast:unsigned long" [count]]

private def EndOffset.tree (narrow : Bool) : EndOffset → Tree
  | .start => memcpy narrow dst src width
  | .finish =>
    let offset : Tree := .node "BinaryOperator -:unsigned int" [n, width]
    memcpy narrow (.node "BinaryOperator +:uint8_t *" [dst, offset])
      (.node "BinaryOperator +:const uint8_t *" [src, offset]) width

def EndsProgram.tree (p : EndsProgram) (narrow : Bool) : Tree :=
  function "copy_ends" "n" "width" [p.first.tree narrow, p.second.tree narrow]

private def Transfer.tree (t : Transfer) (count : Tree) (narrow : Bool) : Tree :=
  let target := match t.target with
    | .dst => dst
    | .cursor => .node "BinaryOperator +:uint8_t *" [dst, done]
  let source := match t.source with
    | .src => src
    | .dst => dst
  memcpy narrow target source count

private def callEnds (w : Nat) : Tree :=
  .node "CallExpr:void" [
    .node ("ImplicitCastExpr FunctionToPointerDecay:void (*)" ++ copyArgs) [
      .node ("DeclRefExpr FunctionDecl copy_ends:void " ++ copyArgs) []],
    dst, src, n, num w]

private def dispatch (minimum : Nat) : List Nat → Tree
  | [] => callEnds minimum
  | w :: ws => .node "IfStmt" [
      .node "BinaryOperator >=:int" [n, num w], callEnds w, dispatch minimum ws]

private def smaller (name : String) (a b : Tree) : Tree :=
  .node "DeclStmt" [.node ("VarDecl " ++ name ++ ":unsigned int") [
    .node "CallExpr:unsigned int" [
      .node "ImplicitCastExpr FunctionToPointerDecay:unsigned int (*)(unsigned int, unsigned int)" [
        .node "DeclRefExpr FunctionDecl smaller:unsigned int (unsigned int, unsigned int)" []], a, b]]]

def MatchProgram.tree (p : MatchProgram) (narrow : Bool) : Tree :=
  let guard : Tree := .node "BinaryOperator &&:int" [
    .node "BinaryOperator &&:int" [
      .node "BinaryOperator <=:int" [n, distance],
      .node "BinaryOperator <=:int" [n, num p.maximum]],
    .node "BinaryOperator >=:int" [n, num p.minimum]]
  function "copy_match" "distance" "n" [
    .node "IfStmt" [guard, .node "CompoundStmt" [
      dispatch p.minimum p.tiers, .node "ReturnStmt" []]],
    smaller "done" distance n, p.seed.tree done narrow,
    .node "WhileStmt" [.node "BinaryOperator <:int" [done, n], .node "CompoundStmt" [
      smaller "chunk" done (.node "BinaryOperator -:unsigned int" [n, done]),
      p.step.tree chunk narrow,
      .node "CompoundAssignOperator +=:unsigned int" [
        .node "DeclRefExpr VarDecl done:unsigned int" [], chunk]]]]

end RegScript.RestrictedC
