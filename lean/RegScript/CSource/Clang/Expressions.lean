import RegScript.CSource.Clang.Integer
import RegScript.Verifier.Trees

/-! Recover the expression language used by the verifier generator from
typed Clang nodes. The program reader checks the complete reconstructed
tree before exposing an expression to a consumer. -/
namespace RegScript.CSource.Clang
open RestrictedC.Verifier

def split (s : String) (sep : Char) : String × String :=
  let xs := tagChars s
  (String.ofList (xs.takeWhile (· != sep)),String.ofList ((xs.dropWhile (· != sep)).drop 1))

private def castKind : String → Option Cast
  | "IntegralCast" => some .integral
  | "IntegralToBoolean" => some .truth
  | "BitCast" => some .bit
  | "NoOp" => some .noop
  | "NullToPointer" => some .nullPtr
  | "ArrayToPointerDecay" => some .array
  | "FunctionToPointerDecay" | "BuiltinFnToFnPtr" => some .function
  | "LValueToRValue" => some .unqual
  | _ => none

private def reference (arg ty : String) : Option Expr :=
  let (kind,name) := split arg ' '
  match kind with
  | "VarDecl" => some (.var name ty)
  | "ParmVarDecl" => some (.param name ty)
  | "EnumConstantDecl" => some (.enumVal name)
  | "FunctionDecl" => some (.fn name ty)
  | _ => none

private def build (node : Tree) (tag : String) (args : List Expr) : Option Expr := do
  let (head,ty) := split tag ':'
  let (kind,arg) := split head ' '
  match kind,args with
  | "DeclRefExpr",[] => reference arg ty
  | "IntegerLiteral",[] => return .num (← Tree.literal ty node) ty
  | "ImplicitCastExpr",[x] =>
    if arg == "LValueToRValue" && x.ty == ty then return .load x
    return .convert (← castKind arg) ty x
  | "CStyleCastExpr",[x] =>
    if arg == "NullToPointer" && ty == "void *" then return .null
    return .cast (← castKind arg) ty x
  | "MemberExpr",[x] =>
    let chars := tagChars arg
    if chars.head? == some '.' then return .dot (String.ofList (chars.drop 1)) ty x
    return .arrow (String.ofList (chars.drop 2)) ty x
  | "UnaryOperator",[x] =>
    let (fixity,op) := split arg ' '
    if fixity == "postfix" then return .post op ty x
    return .unary arg ty x
  | "BinaryOperator",[x,y] => return .op arg ty x y
  | "CompoundAssignOperator",[x,y] =>
    let (op,types) := split arg ' '
    if types.isEmpty then return .update op ty ty x y
    let (lhs,rhs) := split (String.ofList ((tagChars types).drop 1).dropLast) ','
    guard (types == s!"[{lhs},{rhs}]" && lhs == rhs)
    return .update op ty lhs x y
  | "ConditionalOperator",[c,x,y] => return .cond ty c x y
  | "ArraySubscriptExpr",[base,index] => return .index ty base index
  | "CallExpr",f::xs => return .call ty f xs
  | "UnaryExprOrTypeTraitExpr",[x] => return .sizeOfExpr (.group x)
  | "UnaryExprOrTypeTraitExpr",[] =>
    if arg == "alignof(max_align_t)" then return .alignment
    return .sizeOfTy (String.ofList ((tagChars arg).drop 7).dropLast)
  | "CompoundLiteralExpr",[x] => return .literal ty x
  | "InitListExpr",xs => return .init ty xs
  | "ImplicitValueInitExpr",[] => return .zero ty
  | "ArrayFiller",xs => return .filling xs
  | _,_ => none

mutual
  def expression : Tree → Option Expr
    | t@(.node tag children) => do build t tag (← expressions children)
  private def expressions : List Tree → Option (List Expr)
    | [] => some []
    | x :: xs => do return (← expression x) :: (← expressions xs)
end

end RegScript.CSource.Clang
