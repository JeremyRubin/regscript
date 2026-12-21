import RegScript.CSourceTree
import RegScript.Verifier.IR

/-! Predict the typed Clang syntax directly from the program. This module
has no access to the C printer. -/
namespace RegScript.RestrictedC.Verifier
open CSource (Tree)

private def Cast.name : Cast → String
  | .integral => "IntegralCast"
  | .truth => "IntegralToBoolean"
  | .bit => "BitCast"
  | .noop => "NoOp"
  | .nullPtr => "NullToPointer"
  | .array => "ArrayToPointerDecay"
  | .function => "FunctionToPointerDecay"
  | .unqual => "LValueToRValue"

private def lit (n : Nat) (ty : Ty) : Tree := .node s!"IntegerLiteral {n}:{ty}" []

/-- Both LP64 targets use unsigned long for size_t. A uint64_t
backed by unsigned long has the same rank as size_t. If unsigned
long long backs it, Clang emits the extra integer conversions. -/
inductive WordABI where | ulong | ullong

private def WordABI.constantType (abi : WordABI) (t : Ty) : Ty :=
  match abi with
  | .ullong => t
  | .ulong => if t == "unsigned long long" then "unsigned long" else t

private def WordABI.identity (abi : WordABI) (k : Cast) (t : Ty) (x : Expr) : Bool :=
  match abi, k with
  | .ulong, .integral =>
    (t == w64 && (x.ty == sz || x.ty == "unsigned long")) || (t == sz && x.ty == w64)
  | _, _ => false

-- When the left operand's promotion disappears in size_t + uint64_t,
-- Clang reports the common underlying type on the binary operator.
private def WordABI.result (abi : WordABI) (op : String) (t : Ty) (x : Expr) : Ty :=
  match abi, x with
  | .ulong, .convert .integral dest src =>
    if op == "+" && t == w64 && dest == w64 && src.ty == sz then "unsigned long"
    else abi.constantType t
  | _, _ => abi.constantType t

mutual

def Expr.tree (abi : WordABI) : Expr → Tree
  | .var n t => .node s!"DeclRefExpr VarDecl {n}:{t}" []
  | .param n t => .node s!"DeclRefExpr ParmVarDecl {n}:{t}" []
  | .enumVal n => .node s!"DeclRefExpr EnumConstantDecl {n}:int" []
  | .fn n t => .node s!"DeclRefExpr FunctionDecl {n}:{t}" []
  | .num n t | .hex n t => lit n t
  | .yes => lit 1 i
  | .no => lit 0 i
  | .one32 => lit 1 u
  | .null => .node "CStyleCastExpr NullToPointer:void *" [lit 0 i]
  | .signBit =>
    let t := abi.constantType "unsigned long long"
    .node s!"BinaryOperator <<:{t}" [lit 1 t, lit 63 i]
  | .maxVal n => lit (2 ^ (if n = 0 then 64 else n) - 1) (abi.constantType (Expr.maxVal n).ty)
  | .group x | .designator _ x => x.tree abi
  | .load x => .node ("ImplicitCastExpr LValueToRValue:" ++ x.ty) [x.tree abi]
  | .convert k t x =>
    if abi.identity k t x then x.tree abi
    else
      let kind := match k,x with
        | .function,.fn _ "<builtin fn type>" => "BuiltinFnToFnPtr"
        | _,_ => k.name
      .node s!"ImplicitCastExpr {kind}:{abi.constantType t}" [x.tree abi]
  | .cast k t x =>
    let how := if abi.identity k t x then Cast.noop else k
    .node s!"CStyleCastExpr {how.name}:{t}" [x.tree abi]
  | .unary sym t x => .node s!"UnaryOperator {sym}:{t}" [x.tree abi]
  | .post sym t x => .node s!"UnaryOperator postfix {sym}:{t}" [x.tree abi]
  | .op sym t x y =>
    .node s!"BinaryOperator {sym}:{abi.result sym t x}" [x.tree abi, y.tree abi]
  | .update sym t promoted x y =>
    let cast := if promoted == t then "" else s!" [{promoted},{promoted}]"
    .node s!"CompoundAssignOperator {sym}{cast}:{t}" [x.tree abi, y.tree abi]
  | .cond t c x y => .node s!"ConditionalOperator:{t}" [c.tree abi, x.tree abi, y.tree abi]
  | .call t f xs => .node s!"CallExpr:{t}" (f.tree abi :: exprs abi xs)
  | .index t x y => .node s!"ArraySubscriptExpr:{t}" [x.tree abi, y.tree abi]
  | .dot n t x => .node s!"MemberExpr .{n}:{t}" [x.tree abi]
  | .arrow n t x => .node s!"MemberExpr ->{n}:{t}" [x.tree abi]
  | .sizeOfExpr x => .node "UnaryExprOrTypeTraitExpr sizeof:unsigned long" [x.tree abi]
  | .sizeOfTy t => .node s!"UnaryExprOrTypeTraitExpr sizeof({t}):unsigned long" []
  | .alignment => .node "UnaryExprOrTypeTraitExpr alignof(max_align_t):unsigned long" []
  | .literal t x => .node s!"CompoundLiteralExpr:{t}" [x.tree abi]
  | .init t xs => .node s!"InitListExpr:{t}" (exprs abi xs)
  | .zero t => .node s!"ImplicitValueInitExpr:{t}" []
  | .filling xs => .node "ArrayFiller" (exprs abi xs)

private def exprs (abi : WordABI) : List Expr → List Tree
  | [] => []
  | x :: xs => x.tree abi :: exprs abi xs

end

private def Binding.tree (abi : WordABI) (v : Binding) : Tree :=
  let storage := if v.isStatic then "static " else ""
  .node s!"VarDecl {storage}{v.name}:{v.ty}" (v.init.toList.map (fun x => x.tree abi))

mutual

def Stmt.tree (abi : WordABI) (debugEnabled : Bool) : Stmt → Tree
  | .absent => .node "Empty" []
  | .block xs => .node "CompoundStmt" (stmts abi debugEnabled xs)
  | .declare vs => .node "DeclStmt" (vs.map (Binding.tree abi))
  | .eval e => e.tree abi
  | .ret e => .node "ReturnStmt" [e.tree abi]
  | .exit => .node "ReturnStmt" []
  | .branch c x .absent => .node "IfStmt" [c.tree abi, x.tree abi debugEnabled]
  | .branch c x y => .node "IfStmt" [c.tree abi, x.tree abi debugEnabled, y.tree abi debugEnabled]
  | .forLoop start c inc body => .node "ForStmt"
    [start.tree abi debugEnabled, .node "Empty" [], c.tree abi, inc.tree abi, body.tree abi debugEnabled]
  | .whileLoop c body => .node "WhileStmt" [c.tree abi, body.tree abi debugEnabled]
  | .doLoop body c => .node "DoStmt" [body.tree abi debugEnabled, c.tree abi]
  | .switch e body => .node "SwitchStmt" [e.tree abi, body.tree abi debugEnabled]
  | .label v body => .node "CaseStmt" [
    .node "ImplicitCastExpr IntegralCast:unsigned int" [.node "ConstantExpr:int" [v.tree abi]],
    body.tree abi debugEnabled]
  | .fallback body => .node "DefaultStmt" [body.tree abi debugEnabled]
  | .stop => .node "BreakStmt" []
  | .next => .node "ContinueStmt" []
  | .debug s => if debugEnabled then s.tree abi debugEnabled else .node "Omitted" []
  | .comment _ => .node "Omitted" []
  | .localEnum first rest =>
    let members := (first :: rest).map fun name => Tree.node s!"EnumConstantDecl {name}:int" []
    .node "DeclStmt" [.node "EnumDecl" members]

def stmts (abi : WordABI) (debugEnabled : Bool) : List Stmt → List Tree
  | [] => []
  | x :: xs =>
    match x.tree abi debugEnabled with
    | .node "Omitted" _ => stmts abi debugEnabled xs
    | node => node :: stmts abi debugEnabled xs

end

/-- Dropping comments and disabled debug code commutes with sequencing. -/
theorem stmts_append (abi : WordABI) (debug : Bool) (xs ys : List Stmt) :
    stmts abi debug (xs ++ ys) = stmts abi debug xs ++ stmts abi debug ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, stmts, ih]
    split <;> rfl

def Program.tree (p : Program) (debugEnabled := false) (abi := WordABI.ullong) : Tree :=
  let tys := String.intercalate ", " (p.params.map Binding.ty)
  -- The source proofs reduce this test by definitional equality.
  let sep := if p.result.toList.getLast? == some '*' then "" else " "
  let params := p.params.map fun v => Tree.node s!"ParmVarDecl {v.name}:{v.ty}" []
  .node s!"FunctionDecl {p.storage}{p.name}:{p.result}{sep}({tys})"
    (params ++ [p.body.tree abi debugEnabled])

end RegScript.RestrictedC.Verifier
