import RegScript.CSource.Clang.Verifier

namespace RegScript.CSource.Clang
open RestrictedC.Verifier

/-- The parser proposes a program. The kernel checks that it reproduces
the actual typed tree, including every declaration, cast and operand. -/
structure Imported where
  source : Tree
  program : Program
  projected : source = program.tree false

deriving instance Lean.ToExpr for Cast
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Binding
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Program

/-- Import functions in generator order. Parsing here avoids reducing
string operations for every Clang tag during kernel checking. The two
trees in each proof must be definitionally equal. -/
elab "cPrograms!" unit:str "[" names:str,* "]" : term => do
  let file ← Lean.getFileName
  let imports ← (names.getElems.map (·.getString)).mapM fun name => do
    let tree ← clangTree name file unit.getString #["-D_FORTIFY_SOURCE=0"]
    let some p := read tree | throwErrorAt unit "unsupported Clang tree for {name}"
    let source := Lean.toExpr tree
    return Lean.mkApp3 (Lean.mkConst ``Imported.mk) source (Lean.toExpr p)
      (← Lean.Meta.mkEqRefl source)
  Lean.Meta.mkListLit (Lean.mkConst ``Imported) imports.toList

end RegScript.CSource.Clang
