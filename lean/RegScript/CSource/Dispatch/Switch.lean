import RegScript.CSource.Clang.Declarations
import RegScript.CSource.Dispatch.Table
import RegScript.Verifier.Recovery

namespace RegScript.CSource.Dispatch
open RestrictedC.Verifier Clang

abbrev Arms (α : Type) := List (List (String × Nat) × α)

theorem lookup_eq (name : String) :
    lookup name = (Release.generators.map (Canonical.program Release.layout.val)).find?
      (·.name == name) :=
  congrArg (List.find? fun p : Program => p.name == name) Release.recovered.1

private def peel : Stmt → List String × Stmt
  | .label (.enumVal name) nested =>
    let (names, first) := peel nested
    (name :: names, first)
  | first => ([], first)

/-- Clang attaches nested case labels to the first statement only.
Collect its following siblings up to the next label. Match the whole
group, including casts and argument order, to a unique action. -/
def readArms (unit name : String) (actions : List α) (code : α → List Stmt) :
    Lean.Elab.Term.TermElabM (Arms α) := do
  let some p := lookup name | throwError "missing imported function {name}"
  let .block statements := p.body | throwError "expected a compound body in {name}"
  let some (.switch _ (.block body)) := statements.getLast?
    | throwError "expected a final switch in {name}"
  let .fallback _ :: rest := body.reverse | throwError "expected a final default in {name}"
  let file ← Lean.getFileName
  let mut table := []
  let mut tail := []
  for stmt in rest do
    let (names, first) := peel stmt
    tail := first :: tail
    if names.isEmpty then continue
    let actual := (Stmt.block tail).tree .ullong false
    let [target] := actions.filter fun a =>
        actual.same ((Stmt.block (code a)).tree Release.layout.val false)
      | throwError "unsupported or ambiguous arm in {name}: {names}"
    let labels ← names.mapM fun label => do
      return (label, ← clangEnum label file unit #["-D_FORTIFY_SOURCE=0"])
    table := (labels, target) :: table
    tail := []
  unless tail.isEmpty do throwError "unlabelled statement before first case in {name}"
  return table

def switchBody (op : Expr) (arms : Arms α) (code : α → List Stmt) : Stmt :=
  let cases := arms.flatMap fun (labels, target) =>
    match code target with
    | [] => []
    | first :: tail => labels.foldr (fun tag s => .label (.enumVal tag.1) s) first :: tail
  .switch op (.block (cases ++ [.fallback (.ret (.convert .truth b .no))]))

/-- The selector and destination are both unsigned. Swapping the two
formals preserves the C function type and every statement in its body. -/
def declaration (name selector : String) (body : Stmt) : Program :=
  ⟨name,b,"",[.named "m" "Machine *", .named "r" "Reader *",
    .named selector u, .named "dst" u],body⟩

/-- Compare the entire declaration, independently of the order chosen
by the generator. Bind each call to the same symbol in the import. -/
def Recovered (p : Program) (name selector : String) (body : Stmt) : Prop :=
  let expected := declaration name selector body
  p = expected ∧ lookup name = some (Canonical.program Release.layout.val expected)

structure Table (p : Program) (name selector : String) (render : Arms α → Stmt) where
  arms : Arms α
  recovered : Recovered p name selector (render arms)

def Table.select {p : Program} {name selector : String} {render : Arms α → Stmt}
    (t : Table p name selector render) (op : Nat) : Option α :=
  (t.arms.find? fun (labels, _) => labels.any (fun (_, n) => op == n)).map Prod.snd

end RegScript.CSource.Dispatch
