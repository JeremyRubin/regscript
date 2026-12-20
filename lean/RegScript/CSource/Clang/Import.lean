import RegScript.CSource.Clang.Verifier

namespace RegScript.CSource.Clang
open RestrictedC.Verifier

/-- An always-inline attribute is attached to the declaration, after
the compound statement in Clang's JSON. Keep it out of the body. -/
def declaration (p : Program) (alwaysInline : Bool) : Tree :=
  if alwaysInline then
    let .node tag xs := p.tree false
    .node tag (xs ++ [.node "AlwaysInlineAttr" []])
  else p.tree false

/-- The parser proposes a program. The kernel checks that it reproduces
the actual typed tree, including every declaration, cast and operand. -/
structure Imported where
  source : Tree
  program : Program
  alwaysInline : Bool
  projected : source = declaration program alwaysInline

def Imported.tree (x : Imported) := declaration x.program x.alwaysInline

theorem Imported.trees (xs : List Imported) : xs.map Imported.source = xs.map Imported.tree :=
  List.map_congr_left fun x _ => x.projected

theorem Imported.plain (xs : List Imported) (plain : xs.all (fun x => !x.alwaysInline) = true) :
    xs.map Imported.source = (xs.map Imported.program).map (fun p => p.tree false) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x mem
  have off := List.all_eq_true.mp plain x mem
  simp only [Bool.not_eq_true'] at off
  rw [x.projected,off]
  rfl

deriving instance Lean.ToExpr for Cast
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Binding
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Program

private def body : Tree → Bool × Tree
  | t@(.node tag children) =>
    match children.reverse with
    | .node "AlwaysInlineAttr" [] :: rest => (true,.node tag rest.reverse)
    | _ => (false,t)

/-- Import functions in generator order. Parsing here avoids reducing
string operations for every Clang tag during kernel checking. The two
trees in each proof must be definitionally equal. -/
elab "cPrograms!" unit:str flags:str* "[" names:str,* "]" : term => do
  let file ← Lean.getFileName
  let options := #["-D_FORTIFY_SOURCE=0"] ++ flags.map (·.getString)
  let imports ← (names.getElems.map (·.getString)).mapM fun name => do
    let tree ← clangTree name file unit.getString options
    let (attr,t) := body tree
    let some p := read t | throwErrorAt unit "unsupported Clang tree for {name}"
    let source := Lean.toExpr tree
    return Lean.mkApp4 (Lean.mkConst ``Imported.mk) source (Lean.toExpr p) (Lean.toExpr attr)
      (← Lean.Meta.mkEqRefl source)
  Lean.Meta.mkListLit (Lean.mkConst ``Imported) imports.toList

end RegScript.CSource.Clang
