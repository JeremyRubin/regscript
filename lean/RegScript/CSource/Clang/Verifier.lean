import RegScript.CSource.Clang.Expressions
import RegScript.CSource.Clang.Equality

namespace RegScript.CSource.Clang
open RestrictedC.Verifier

private def binding : Tree → Option Binding
  | .node tag children => do
    let (head,ty) := split tag ':'
    let (_,decl) := split head ' '
    let (storage,rest) := split decl ' '
    let localStatic := storage == "static"
    let name := if localStatic then rest else decl
    match children with
    | [] => return {name,ty,isStatic := localStatic}
    | [x] => return {name,ty,isStatic := localStatic,init := some (← expression x)}
    | _ => none

/-- Only anonymous enums with implicit consecutive int values are
in this fragment. An explicit initializer has a child expression. -/
private def enumerator : Tree → Option String
  | .node tag [] => do
    let (head,ty) := split tag ':'
    let (kind,name) := split head ' '
    guard (kind == "EnumConstantDecl" && ty == "int" && !name.isEmpty)
    return name
  | _ => none

mutual
  private def statement : Tree → Option Stmt
    | .node "Empty" [] => some .absent
    | .node "CompoundStmt" xs => return .block (← statements xs)
    | .node "DeclStmt" [.node "EnumDecl" (first :: rest)] =>
      return .localEnum (← enumerator first) (← rest.mapM enumerator)
    | .node "DeclStmt" xs => return .declare (← xs.mapM binding)
    | .node "ReturnStmt" [] => some .exit
    | .node "ReturnStmt" [x] => return .ret (← expression x)
    | .node "IfStmt" [c,x] => return .branch (← expression c) (← statement x) .absent
    | .node "IfStmt" [c,x,y] => return .branch (← expression c) (← statement x) (← statement y)
    | .node "ForStmt" [init,.node "Empty" [],test,inc,body] => do
      return .forLoop (← statement init) (← expression test) (← expression inc) (← statement body)
    | .node "WhileStmt" [c,x] => return .whileLoop (← expression c) (← statement x)
    | .node "DoStmt" [x,c] => return .doLoop (← statement x) (← expression c)
    | .node "SwitchStmt" [key,body] => return .switch (← expression key) (← statement body)
    | .node "CaseStmt" [.node "ImplicitCastExpr IntegralCast:unsigned int"
        [.node "ConstantExpr:int" [v]],first] => return .label (← expression v) (← statement first)
    | .node "DefaultStmt" [first] => return .fallback (← statement first)
    | .node "BreakStmt" [] => some .stop
    | .node "ContinueStmt" [] => some .next
    | t => return .eval (← expression t)
  private def statements : List Tree → Option (List Stmt)
    | [] => some []
    | x :: xs => do return (← statement x) :: (← statements xs)
end

private def signature (tag : String) : String × String × String :=
  let (head,types) := split tag ':'
  let (_,decl) := split head ' '
  let (storage,name) := split decl ' '
  let (result,_) := split types '('
  let chars := tagChars result
  let result := if chars.getLast? == some ' ' then String.ofList chars.dropLast else result
  if name.isEmpty then (decl,result,"")
  else
    let (modifier,rest) := split name ' '
    if modifier == "inline" then (rest,result,storage ++ " inline ")
    else (name,result,storage ++ " ")

def parse : Tree → Option Program
  | .node tag children => do
    let (name,result,storage) := signature tag
    let body :: params := children.reverse | none
    return ⟨name,result,storage,← params.reverse.mapM binding,← statement body⟩

/-- Accept the parse only if every tag, type and child is reproduced,
including the exact function type and the casts on both operands. -/
def read (t : Tree) : Option Program :=
  (parse t).filter fun p => t.same (p.tree false)

theorem sound {t : Tree} {p : Program} (ok : read t = some p) : t = p.tree false :=
  (Tree.same_iff _ _).mp (Option.filter_eq_some_iff.mp ok).2

theorem recover {t : Tree} {p : Program} (parsed : parse t = some p) (typed : t = p.tree false) :
    read t = some p := by
  exact Option.filter_eq_some_iff.mpr ⟨parsed,(Tree.same_iff _ _).mpr typed⟩

/-- This only asserts injectivity for recovered programs. Comments,
grouping and alternative literal spellings can disappear in Clang. -/
theorem injective {a b : Program} (ha : read (a.tree false) = some a)
    (hb : read (b.tree false) = some b) (same : a.tree false = b.tree false) : a = b :=
  Option.some.inj (ha.symm.trans ((congrArg read same).trans hb))

end RegScript.CSource.Clang
