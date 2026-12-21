import RegScript.HashPricingTrees
import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer

namespace RegScript.CSource.Price
open RestrictedC.Pricing

private def name (leading tag : String) :=
  String.ofList ((tag.toList.drop leading.length).takeWhile fun c => c != ':')

private def variableName : String → Option Arg
  | "len" => some .len
  | "length" => some .length
  | "parts" => some .parts
  | "prefix" => some .pre
  | "width" => some .width
  | "size" => some .size
  | "rounds" => some .rounds
  | "preimage" => some .preimage
  | "depth" => some .depth
  | "leaf" => some .leaf
  | "logical_blocks" => some .logical
  | "setup" => some .setup
  | "revisits" => some .revisits
  | _ => none

private def param : Tree → Option Arg
  | .node tag [] => variableName (name "ParmVarDecl " tag)
  | _ => none

private def reference : Tree → Option Arg
  | .node _ [.node tag []] =>
    variableName (name "DeclRefExpr ParmVarDecl " tag) <|>
      variableName (name "DeclRefExpr VarDecl " tag)
  | _ => none

private def operator (tag : String) : Option Op :=
  match (tag.toList.drop "BinaryOperator ".length).head? with
  | some '+' => some .add
  | some '-' => some .sub
  | some '*' => some .mul
  | some '/' => some .div
  | some '%' => some .rem
  | _ => none

/-- Read expression structure and operands. The final tree comparison
checks each implicit promotion, helper signature and expression type. -/
def expr : Tree → Option Expr
  | .node "ImplicitCastExpr IntegralCast:size_t" [v]
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [v] => expr v
  | .node "CallExpr:size_t" [_,v,.node "ImplicitCastExpr IntegralCast:size_t" [w]] => do
    return .units (← expr v) (← Tree.literal "int" w)
  | .node "CallExpr:size_t" [_,v] => do return .blocks (← expr v)
  | .node _ [test,yes,no] => do return .choose (← reference test) (← expr yes) (← expr no)
  | .node tag [l,r] => do return .bin (← operator tag) (← expr l) (← expr r)
  | t@(.node _ [_]) => return .var (← reference t)
  | t => return .lit (← Tree.literal "int" t)

private def body : List Tree → Option (Option (Arg × Expr) × Expr)
  | [.node "ReturnStmt" [e]] => do return (none,← expr e)
  | [.node "DeclStmt" [.node tag [init]],.node "ReturnStmt" [e]] => do
    let localName ← variableName (name "VarDecl " tag)
    return (some (localName,← expr init),← expr e)
  | _ => none

private def parse (t : Tree) : Option Program := do
  let .node tag children := t
  let .node "CompoundStmt" stmts :: rev := children.reverse | none
  let (binding,result) ← body stmts
  return ⟨name "FunctionDecl static " tag,← rev.reverse.mapM param,binding,result⟩

def read (t : Tree) : Option Program :=
  (parse t).filter fun p => t.same p.tree

theorem sound {t : Tree} {p : Program} (ok : read t = some p) : t = p.tree :=
  (Tree.same_iff _ _).mp (Option.filter_eq_some_iff.mp ok).2

/-- Any two programs that survive recovery are distinguished by their
typed trees. This does not assume that arbitrary C is in the language. -/
theorem injective {a b : Program} (ha : read a.tree = some a) (hb : read b.tree = some b)
    (same : a.tree = b.tree) : a = b :=
  Option.some.inj (ha.symm.trans ((congrArg read same).trans hb))

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem blocks_round_trip : read blocksProgram.tree = some blocksProgram := by
  have parsed : parse blocksProgram.tree = some blocksProgram := by rfl
  simp [read,parsed]

theorem vector_round_trip : read vector.tree = some vector := by
  have parsed : parse vector.tree = some vector := by rfl
  simp [read,parsed]

theorem chain_round_trip : read chain.tree = some chain := by
  have parsed : parse chain.tree = some chain := by rfl
  simp [read,parsed]

theorem declared_chain_round_trip : read declaredChain.tree = some declaredChain := by
  have parsed : parse declaredChain.tree = some declaredChain := by rfl
  simp [read,parsed]

theorem path_blocks_round_trip : read pathBlocks.tree = some pathBlocks := by
  have parsed : parse pathBlocks.tree = some pathBlocks := by rfl
  simp [read,parsed]

theorem path_round_trip : read path.tree = some path := by
  have parsed : parse path.tree = some path := by rfl
  simp [read,parsed]

theorem declared_path_round_trip : read declaredPath.tree = some declaredPath := by
  have parsed : parse declaredPath.tree = some declaredPath := by rfl
  simp [read,parsed]

end RegScript.CSource.Price
