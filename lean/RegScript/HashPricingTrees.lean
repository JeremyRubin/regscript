import RegScript.CSourceTree
import RegScript.HashPricing

/-! The price helpers use integer literals, unsigned operands and size_t.
Model the implicit conversions selected for the checked LP64 target. -/
namespace RegScript.RestrictedC.Pricing

open CSource (Tree)

private def Arg.ty (a : Arg) := if a.isUnsigned then "unsigned int" else "size_t"

private structure Operand where
  ty : String
  tree : Tree

private def Operand.as (a : Operand) (ty : String) :=
  if a.ty == ty then a.tree else Tree.node ("ImplicitCastExpr IntegralCast:" ++ ty) [a.tree]

private def common (a b : Operand) :=
  if a.ty == "size_t" || b.ty == "size_t" then "size_t"
  else if a.ty == "unsigned int" || b.ty == "unsigned int" then "unsigned int" else "int"

private def ref (v : Arg) : Operand :=
  let storage := match v with | .setup | .revisits => "VarDecl" | _ => "ParmVarDecl"
  ⟨v.ty, .node ("ImplicitCastExpr LValueToRValue:" ++ v.ty) [
    .node s!"DeclRefExpr {storage} {v.name}:{v.ty}" []]⟩

private def literal (n : Nat) : Operand := ⟨"int", .node s!"IntegerLiteral {n}:int" []⟩

private def call (name : String) (args : List Operand) : Operand :=
  let params := "(" ++ String.intercalate ", " (args.map fun _ => "size_t") ++ ")"
  let fn := Tree.node ("ImplicitCastExpr FunctionToPointerDecay:size_t (*)" ++ params)
    [.node ("DeclRefExpr FunctionDecl " ++ name ++ ":size_t " ++ params) []]
  ⟨"size_t", .node "CallExpr:size_t" (fn :: args.map (·.as "size_t"))⟩

private def Expr.tree : Expr → Operand
  | .var v => ref v
  | .lit n => literal n
  | .units e w => call "units" [e.tree, literal w]
  | .blocks e => call "blocks" [e.tree]
  | .choose x a b =>
    let ty := common a.tree b.tree
    ⟨ty, .node ("ConditionalOperator:" ++ ty) [(ref x).tree, a.tree.as ty, b.tree.as ty]⟩
  | .bin op a b =>
    let ty := common a.tree b.tree
    let sym := match op with
      | .add => "+"
      | .sub => "-"
      | .mul => "*"
      | .div => "/"
      | .rem => "%"
    ⟨ty, .node s!"BinaryOperator {sym}:{ty}" [a.tree.as ty, b.tree.as ty]⟩

/-- Use the same common type that determines the casts in the Clang tree. -/
def Expr.bits (e : Expr) (sizeBits : Nat) : Nat :=
  if e.tree.ty == "size_t" then sizeBits else 32

theorem Expr.bits_ge (e : Expr) (sizeBits : Nat) (h : 32 ≤ sizeBits) :
    32 ≤ e.bits sizeBits := by
  unfold bits
  split <;> omega

def Program.tree (p : Program) : Tree :=
  let params := String.intercalate ", " (p.args.map Arg.ty)
  let decls := p.args.map fun a => Tree.node s!"ParmVarDecl {a.name}:{a.ty}" []
  let localVar := p.bind.toList.map fun (a, e) =>
    Tree.node "DeclStmt" [.node s!"VarDecl {a.name}:size_t" [e.tree.as "size_t"]]
  let body := Tree.node "CompoundStmt" (localVar ++ [.node "ReturnStmt" [p.result.tree.as "size_t"]])
  .node s!"FunctionDecl static {p.name}:size_t ({params})" (decls ++ [body])

end RegScript.RestrictedC.Pricing
