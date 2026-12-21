import RegScript.CSource.Clang.Verifier

/-! Syntax retained by the typed Clang projection in a release build.
Compute this directly on the generator's IR, without printing C,
reading a tree or running the importer. -/
namespace RegScript.CSource.Clang
open RestrictedC.Verifier

namespace Canonical

private def constant (abi : WordABI) (t : Ty) : Ty :=
  match abi with
  | .ullong => t
  | .ulong => if t == "unsigned long long" then "unsigned long" else t

private def redundant (abi : WordABI) (kind : Cast) (dest source : Ty) : Bool :=
  match abi,kind with
  | .ulong,.integral =>
    (dest == w64 && (source == sz || source == "unsigned long")) || (dest == sz && source == w64)
  | _,_ => false

private def result (abi : WordABI) (op : String) (t : Ty) (lhs : Expr) : Ty :=
  match abi,lhs with
  | .ulong,.convert .integral dest x =>
    if op == "+" && t == w64 && dest == w64 && x.ty == sz then "unsigned long" else constant abi t
  | _,_ => constant abi t

mutual
  def expr (abi : WordABI) : Expr → Expr
    | .hex n t => .num n t
    | .yes => .num 1 i
    | .no => .num 0 i
    | .one32 => .num 1 u
    | .signBit =>
      let t := constant abi "unsigned long long"
      .op "<<" t (.num 1 t) (.num 63 i)
    | .maxVal n => .num (2 ^ (if n = 0 then 64 else n) - 1) (constant abi (Expr.maxVal n).ty)
    | .group x | .designator _ x => expr abi x
    | .load x => .load (expr abi x)
    | .convert k t x =>
      if redundant abi k t x.ty then expr abi x else .convert k (constant abi t) (expr abi x)
    | .cast k t x => .cast (if redundant abi k t x.ty then .noop else k) t (expr abi x)
    | .unary op t x => .unary op t (expr abi x)
    | .post op t x => .post op t (expr abi x)
    | .op op t x y => .op op (result abi op t x) (expr abi x) (expr abi y)
    | .update op t p x y => .update op t p (expr abi x) (expr abi y)
    | .cond t c x y => .cond t (expr abi c) (expr abi x) (expr abi y)
    | .call t f xs => .call t (expr abi f) (exprs abi xs)
    | .index t x y => .index t (expr abi x) (expr abi y)
    | .dot n t x => .dot n t (expr abi x)
    | .arrow n t x => .arrow n t (expr abi x)
    | .sizeOfExpr x => .sizeOfExpr (.group (expr abi x))
    | .literal t x => .literal t (expr abi x)
    | .init t xs => .init t (exprs abi xs)
    | .filling xs => .filling (exprs abi xs)
    | x => x
  private def exprs (abi : WordABI) : List Expr → List Expr
    | [] => []
    | x :: xs => expr abi x :: exprs abi xs
end

private def variableDecl (abi : WordABI) (v : Binding) : Binding :=
  {v with init := v.init.map (expr abi), bound := none}

mutual
  private def stmt (abi : WordABI) : Stmt → Stmt
    | .block xs => .block (stmts abi xs)
    | .declare vars => .declare (vars.map (variableDecl abi))
    | .eval e => .eval (expr abi e)
    | .ret e => .ret (expr abi e)
    | .branch c x y => .branch (expr abi c) (stmt abi x) (stmt abi y)
    | .forLoop start c inc body =>
      .forLoop (stmt abi start) (expr abi c) (expr abi inc) (stmt abi body)
    | .whileLoop c body => .whileLoop (expr abi c) (stmt abi body)
    | .doLoop body c => .doLoop (stmt abi body) (expr abi c)
    | .switch e body => .switch (expr abi e) (stmt abi body)
    | .label v first => .label (expr abi v) (stmt abi first)
    | .fallback first => .fallback (stmt abi first)
    | x => x
  private def stmts (abi : WordABI) : List Stmt → List Stmt
    | [] => []
    | .debug _ :: rest | .comment _ :: rest => stmts abi rest
    | s :: rest => stmt abi s :: stmts abi rest
end

def program (abi : WordABI) (p : Program) : Program :=
  {p with params := p.params.map (variableDecl abi), body := stmt abi p.body}

end Canonical

end RegScript.CSource.Clang
