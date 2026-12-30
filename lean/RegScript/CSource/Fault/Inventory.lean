import RegScript.CSource.Clang.Release
import RegScript.CSource.Fault.Code

/-! Compare the operations in compiled expressions directly with the
ordered Clang trees. This is a static inventory, including unselected
arms and discarded results. It does not assert a runtime trace. -/
namespace RegScript.CSource.Fault.Inventory
open RestrictedC.Verifier (Ty Cast Expr Binding Stmt Program)

mutual
  /-- Keep the expression type and position of sizeof, but omit the
  unevaluated operand. A case selector is a compile-time constant. -/
  def source : Tree → Tree
    | .node "UnaryExprOrTypeTraitExpr sizeof:unsigned long" [_] =>
      .node "UnaryExprOrTypeTraitExpr sizeof:unsigned long" []
    | .node "CaseStmt" [.node "ImplicitCastExpr IntegralCast:unsigned int"
        [.node "ConstantExpr:int" [_]],body] => .node "CaseStmt" [source body]
    | .node tag xs => .node tag (sources xs)
  private def sources : List Tree → List Tree
    | [] => []
    | x::xs => source x :: sources xs
end

private def cast : Cast → String
  | .integral => "IntegralCast"
  | .truth => "IntegralToBoolean"
  | .bit => "BitCast"
  | .noop => "NoOp"
  | .nullPtr => "NullToPointer"
  | .array => "ArrayToPointerDecay"
  | .function => "FunctionToPointerDecay"
  | .unqual => "LValueToRValue"

/-- Each strict instruction must name its own operation. An ordinary
binary operation cannot stand in for a short-circuit instruction. -/
private def strict : Op → List Code → Option String
  | .atom (.param n t), [] => some s!"DeclRefExpr ParmVarDecl {n}:{t}"
  | .atom (.var n t), [] => some s!"DeclRefExpr VarDecl {n}:{t}"
  | .atom (.fn n t), [] => some s!"DeclRefExpr FunctionDecl {n}:{t}"
  | .atom (.enumVal n), [] => some s!"DeclRefExpr EnumConstantDecl {n}:int"
  | .atom (.num n t), [] => some s!"IntegerLiteral {n}:{t}"
  | .atom (.zero t), [] => some s!"ImplicitValueInitExpr:{t}"
  | .atom (.sizeOfExpr _), [] => some "UnaryExprOrTypeTraitExpr sizeof:unsigned long"
  | .atom (.sizeOfTy t), [] => some s!"UnaryExprOrTypeTraitExpr sizeof({t}):unsigned long"
  | .atom .alignment, [] => some "UnaryExprOrTypeTraitExpr alignof(max_align_t):unsigned long"
  | .read t, [_] => some s!"ImplicitCastExpr LValueToRValue:{t}"
  | .convert false .function t, [.strict (.atom (.fn _ "<builtin fn type>")) []] =>
    some s!"ImplicitCastExpr BuiltinFnToFnPtr:{t}"
  | .convert false k t, [_] => some s!"ImplicitCastExpr {cast k}:{t}"
  | .convert true k t, [_] => some s!"CStyleCastExpr {cast k}:{t}"
  | .unary op t, [_] => some s!"UnaryOperator {op}:{t}"
  | .post op t, [_] => some s!"UnaryOperator postfix {op}:{t}"
  | .binary op t _, [_,_] =>
    if op == "&&" || op == "||" then none else some s!"BinaryOperator {op}:{t}"
  | .modify op t p, [_,_] =>
    let extra := if p == t then "" else s!" [{p},{p}]"
    some s!"CompoundAssignOperator {op}{extra}:{t}"
  | .call t, _::_ => some s!"CallExpr:{t}"
  | .index t, [_,_] => some s!"ArraySubscriptExpr:{t}"
  | .field false n t, [_] => some s!"MemberExpr .{n}:{t}"
  | .field true n t, [_] => some s!"MemberExpr ->{n}:{t}"
  | .literal t, [_] => some s!"CompoundLiteralExpr:{t}"
  | .init t, _ => some s!"InitListExpr:{t}"
  | .filling, _ => some "ArrayFiller"
  | _, _ => none

mutual
  def code : Code → Option Tree
    -- The importer encodes this exact cast of literal zero as a null constant.
    | .strict (.atom .null) [] =>
      some (.node "CStyleCastExpr NullToPointer:void *" [.node "IntegerLiteral 0:int" []])
    | .strict op args => do return .node (← strict op args) (← codes args)
    | .short o t x y => do
      let sym := if o then "||" else "&&"
      return .node s!"BinaryOperator {sym}:{t}" [← code x,← code y]
    | .choose t c x y => do
      return .node s!"ConditionalOperator:{t}" [← code c,← code x,← code y]
  private def codes : List Code → Option (List Tree)
    | [] => some []
    | x::xs => do return (← code x) :: (← codes xs)
end

private def expression (e : Expr) := code (compile e)

private def binding (v : Binding) : Option Tree := do
  let storage := if v.isStatic then "static " else ""
  return .node s!"VarDecl {storage}{v.name}:{v.ty}" (← v.init.toList.mapM expression)

mutual
  def statement : Stmt → Option Tree
    | .absent => some (.node "Empty" [])
    | .block xs => do return .node "CompoundStmt" (← statements xs)
    | .declare vs => do return .node "DeclStmt" (← vs.mapM binding)
    | .eval x => expression x
    | .ret x => do return .node "ReturnStmt" [← expression x]
    | .exit => some (.node "ReturnStmt" [])
    | .branch c y .absent => do return .node "IfStmt" [← expression c,← statement y]
    | .branch c y n => do return .node "IfStmt" [← expression c,← statement y,← statement n]
    | .forLoop start c inc body => do
      return .node "ForStmt" [← statement start,.node "Empty" [],← expression c,
        ← expression inc,← statement body]
    | .whileLoop c body => do return .node "WhileStmt" [← expression c,← statement body]
    | .doLoop body c => do return .node "DoStmt" [← statement body,← expression c]
    | .switch key body => do return .node "SwitchStmt" [← expression key,← statement body]
    | .label _ body => do return .node "CaseStmt" [← statement body]
    | .fallback body => do return .node "DefaultStmt" [← statement body]
    | .stop => some (.node "BreakStmt" [])
    | .next => some (.node "ContinueStmt" [])
    | .localEnum first rest =>
      let items := (first::rest).map fun n => Tree.node s!"EnumConstantDecl {n}:int" []
      some (.node "DeclStmt" [.node "EnumDecl" items])
    | .debug _ | .comment _ => none
  private def statements : List Stmt → Option (List Tree)
    | [] => some []
    | x::xs => do return (← statement x) :: (← statements xs)
end

/-- Parameter declarations and the optional attribute sit outside
the compound statement, leaving a single root for executable sites. -/
def body : Tree → Option Tree
  | .node _ children =>
    match children.reverse with
    | .node "AlwaysInlineAttr" [] :: b :: _ => some (source b)
    | b :: _ => some (source b)
    | [] => none

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000


open Lean Meta Elab Tactic in
/-- As in check_clang_read, reduce the trees in the kernel once. -/
local elab "inventory_rfl" : tactic => liftMetaTactic fun goal => do
  let some (_,lhs,_) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl lhs)
  return []


private def agrees (x : Clang.Imported) : Prop :=
  statement x.program.body = body x.source

open Lean in
/-- Bound peak memory by comparing one body at a time. As with
check_clang_table, the cons proof must exhaust the whole list. -/
local macro "check_inventory " xs:ident count:num &" as " name:ident : command => do
  let mut checks := #[]
  let mut rows := #[]
  for i in [:count.getNat] do
    let id := mkIdent (name.getId.appendAfter s!"_{i}")
    let n := Syntax.mkNumLit (toString i)
    checks := checks.push (← `(private theorem $id : agrees $xs[$n] := by
      unfold agrees
      inventory_rfl))
    rows := rows.push id
  let mut proof ← `(show ∀ x ∈ ([] : List Clang.Imported), agrees x from by simp)
  for id in rows.reverse do
    proof ← `(List.forall_mem_cons.mpr ⟨$id,$proof⟩)
  let result ← `(private theorem $name : ∀ x ∈ $xs, agrees x := $proof)
  return ⟨mkNullNode (checks.push result)⟩

check_inventory Clang.Release.programReader 6 as programReader
check_inventory Clang.Release.walk 20 as walk
check_inventory Clang.Release.batch 10 as batch
check_inventory Clang.Release.workspace 5 as workspace
check_inventory Clang.Release.stack 1 as stack
check_inventory Clang.Release.value 14 as value
check_inventory Clang.Release.policy 18 as policy
check_inventory Clang.Release.hash 9 as hash
check_inventory Clang.Helpers.reader 4 as reader
check_inventory Clang.Helpers.memory 12 as memory
check_inventory Clang.Helpers.banks 11 as banks
check_inventory Clang.Helpers.pricing 5 as pricing
check_inventory Clang.Reduction.imports 3 as reduction
check_inventory Zstd.Recovery.imports 31 as decoder
check_inventory Zstd.Recovery.portable 1 as portable

private theorem checked : ∀ x ∈ Clang.Release.allImports, agrees x := by
  simp only [Clang.Release.allImports,Clang.Release.imports,Clang.Helpers.imports,
    List.forall_mem_append,and_assoc]
  exact ⟨programReader,walk,batch,workspace,stack,value,policy,hash,
    reader,memory,banks,pricing,reduction,decoder,portable⟩

theorem release : ∀ x ∈ Clang.Release.allImports,
    ∃ t, body x.source = some t ∧
      (Clang.readDeclaration x.source).bind (fun p => statement p.2.body) = some t := by
  have present : Clang.Release.allImports.all (fun x => (body x.source).isSome) = true := by rfl
  intro x mem
  rw [Clang.Release.declarations x mem]
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp present x mem)
  exact ⟨t,ht,(checked x mem).trans ht⟩

end RegScript.CSource.Fault.Inventory
