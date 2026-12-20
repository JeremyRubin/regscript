import RegScript.CSource.Clang.Verifier

namespace RegScript.CSource.Clang
open RestrictedC.Verifier

/-- An always-inline attribute is attached to the declaration, after
the compound statement in Clang's JSON. Keep it out of the body. -/
private def decorate (tree : Tree) (alwaysInline : Bool) : Tree :=
  if alwaysInline then
    let .node tag xs := tree
    .node tag (xs ++ [.node "AlwaysInlineAttr" []])
  else tree

def declaration (p : Program) (alwaysInline : Bool) : Tree :=
  decorate (p.tree false) alwaysInline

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

def splitAttribute : Tree → Bool × Tree
  | t@(.node tag children) =>
    match children.reverse with
    | .node "AlwaysInlineAttr" [] :: rest => (true,.node tag rest.reverse)
    | _ => (false,t)

/-- Read the trailing declaration attribute separately from the body.
Both pieces are part of the result checked against the generator. -/
def readDeclaration (tree : Tree) : Option (Bool × Program) := do
  let (attr,body) := splitAttribute tree
  return (attr,← read body)

theorem readDeclaration_sound {tree : Tree} {attr : Bool} {p : Program}
    (ok : readDeclaration tree = some (attr,p)) :
    tree = declaration p attr := by
  have restore : decorate (splitAttribute tree).2 (splitAttribute tree).1 = tree := by
    obtain ⟨tag,xs⟩ := tree
    simp only [splitAttribute]
    split
    · rename_i tail eq
      have rev := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_cons] at rev
      simp only [decorate,if_true]
      rw [rev]
    · rfl
  rcases h : splitAttribute tree with ⟨flag,t⟩
  rw [h] at restore
  simp only [readDeclaration,h] at ok
  cases got : read t with
  | none => simp [got] at ok
  | some q =>
    simp [got] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact restore.symm.trans (congrArg (decorate · flag) (sound got))

/-- Import functions in generator order. The parser proposes records
during elaboration. The kernel checks the projection here and the
parser computations in the per-unit proofs. -/
elab "cPrograms!" unit:str flags:str* "[" names:str,* "]" : term => do
  let file ← Lean.getFileName
  let options := #["-D_FORTIFY_SOURCE=0"] ++ flags.map (·.getString)
  let imports ← (names.getElems.map (·.getString)).mapM fun name => do
    let tree ← clangTree name file unit.getString options
    let some (attr,p) := readDeclaration tree | throwErrorAt unit "unsupported Clang tree for {name}"
    let source := Lean.toExpr tree
    return Lean.mkApp4 (Lean.mkConst ``Imported.mk) source (Lean.toExpr p) (Lean.toExpr attr)
      (← Lean.Meta.mkEqRefl source)
  Lean.Meta.mkListLit (Lean.mkConst ``Imported) imports.toList

end RegScript.CSource.Clang
