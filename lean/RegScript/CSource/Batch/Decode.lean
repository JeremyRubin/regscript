import RegScript.CSource.Batch.Code
import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer

namespace RegScript.CSource.BatchDecode
open RestrictedC.Verifier.Batch

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

private def amount : Tree → Option Tree
  | .node "IfStmt" [.node "UnaryOperator !:int" [.node "CallExpr:_Bool" [_,_,n]],_] => some n
  | _ => none

private def unit : Tree → Option Nat
  | .node "CallExpr:size_t" [_,_,.node "ImplicitCastExpr IntegralCast:size_t" [n]] =>
    Tree.literal "int" n
  | _ => none

private def dispatch : Tree → Option DispatchStep
  | .node "UnaryOperator ++:uint32_t" [_] => some .increment
  | t => do
    let .node "ImplicitCastExpr IntegralCast:size_t" [n] ← amount t | none
    .debit <$> Tree.literal "int" n

private def start : Tree → Option Nat
  | .node "DeclStmt" [.node "VarDecl i:unsigned int" [
      .node "ImplicitCastExpr IntegralCast:unsigned int" [n]]] => Tree.literal "int" n
  | _ => none

private def inclusive : Tree → Option Bool
  | .node "BinaryOperator <=:int" _ => some true
  | .node "BinaryOperator <:int" _ => some false
  | _ => none

/-- Recover the cursor representation from the saved word. The complete
tree check below also requires this width for every offset, memcpy,
capacity check and reset. -/
private def width : Tree → Option Nat
  | .node "DeclStmt" [.node "VarDecl previous:uint32_t" []] => some 32
  | _ => none

private def fields (arg visit frame : Tree) : Option BatchRules := do
  let .node _ [_,_,_,_,_,.node "CompoundStmt" [_,_,_,_,source,result]] := arg | none
  let .node "IfStmt" [_,_,.node "IfStmt" [_,.node "CompoundStmt" [
    slot,_,word,_,delta,sign,_,_,_,_]]] := source | none
  let .node "DeclStmt" [.node "VarDecl slot:unsigned int" [.node _ [
    .node "BinaryOperator -:int" [_,base]]]] := slot | none
  let .node "DeclStmt" [.node "VarDecl delta:int64_t" [.node _ [
    .node "BinaryOperator >>:uint32_t" [_,shift]]]] := delta | none
  let .node "IfStmt" [.node "BinaryOperator &:uint32_t" [_,.node _ [mask]],
    .node "BinaryOperator =:int64_t" [_,.node "BinaryOperator -:int64_t" [_,.node _ [bias]]]] :=
      sign | none
  let .node "ReturnStmt" [.node _ [.node "BinaryOperator ||:int" [_,
    .node "BinaryOperator &&:int" [.node _ [.node "CallExpr:_Bool" [_,_,
      .node "BinaryOperator +:size_t" [.node _ [charge],units]]],_]]]] := result | none
  let .node _ [_,_,_,_,_,_,.node "CompoundStmt" [_,.node "WhileStmt" [_,
    .node "CompoundStmt" [_,_,.node "IfStmt" [_,.node "CompoundStmt" steps],
      .node "ForStmt" [reg,_,_,_,_],_]],_]] := visit | none
  let .node _ [_,_,_,.node "CompoundStmt" [_,_,_,_,_,header,_,table,_,_,_,_,loop,_,_,_]] :=
    frame | none
  let .node "IfStmt" [.node _ [.node _ [.node _ [_,.node "BinaryOperator >:int" [
    _,.node "ImplicitCastExpr IntegralCast:uint32_t" [limit]]],_],_],_] := header | none
  let .node "ForStmt" [ordinal,_,bound,_,.node "CompoundStmt" [_,reset,
    .node "IfStmt" [_,.node "CallExpr:void *" [_,_,clear,_]],_]] := loop | none
  return {
    cursorLimitBits := ((← Tree.literal "int" limit) + 1).log2
    cursorBits := ← width word
    firstCursor := ← Tree.literal "int" base
    shift := ← Tree.literal "int" shift
    signMask := ← Tree.literal "int" mask
    negativeBias := ← Tree.literal "int" bias
    argumentBase := ← Tree.literal "int" charge
    argumentUnit := ← unit units
    dispatch := ← steps.mapM dispatch
    firstRegister := ← start reg
    tableUnit := ← unit (← amount table)
    firstOrdinal := ← start ordinal
    throughLast := ← inclusive bound
    resetUnit := ← unit (← amount reset)
    clearByte := ← Tree.literal "int" clear }

/-- One rule set must explain the complete typed calls and control flow
of all three functions, including fields which were skipped above. -/
def read (arg visit frame : Tree) := (fields arg visit frame).filter fun p =>
  arg.same (p.argument.tree false) && visit.same (p.visit.tree false) &&
    frame.same (p.frame.tree false)

theorem sound {arg visit frame : Tree} {p : BatchRules} (ok : read arg visit frame = some p) :
    arg = p.argument.tree false ∧ visit = p.visit.tree false ∧ frame = p.frame.tree false := by
  simpa only [Bool.and_eq_true, Tree.same_iff, and_assoc] using (Option.filter_eq_some_iff.mp ok).2

open RestrictedC.Verifier (Expr stmts)

private def machine : Expr := .param "m" "Machine *"

private def integer (n : Nat) :=
  Tree.literal "int" (.node s!"IntegerLiteral {n}:{RestrictedC.Verifier.i}" [])

private theorem integer_eq (n : Nat) : integer n = some n := Tree.literal_complete "int" n

private def stepTrees (xs : List DispatchStep) :=
  stmts .ullong false (xs.map (DispatchStep.stmt machine))

private theorem steps_eq (xs : List DispatchStep) :
    (stepTrees xs).mapM dispatch = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let t := (x.stmt machine).tree .ullong false
    have emitted : stepTrees (x::xs) = t :: stepTrees xs := by cases x <;> rfl
    have decoded : dispatch t = some x := by
      cases x with
      | increment => rfl
      | debit n =>
        change (DispatchStep.debit <$> integer n) = _
        rw [integer_eq]; rfl
    rw [emitted,List.mapM_cons,decoded,ih]
    rfl

private def extracted (p : BatchRules) : Option BatchRules := do
  return {
    cursorLimitBits := p.cursorLimitBits
    cursorBits := p.cursorBits
    firstCursor := ← integer p.firstCursor
    shift := ← integer p.shift
    signMask := ← integer p.signMask
    negativeBias := ← integer p.negativeBias
    argumentBase := ← integer p.argumentBase
    argumentUnit := ← integer p.argumentUnit
    dispatch := ← (stepTrees p.dispatch).mapM dispatch
    firstRegister := ← integer p.firstRegister
    tableUnit := ← integer p.tableUnit
    firstOrdinal := ← integer p.firstOrdinal
    throughLast := p.throughLast
    resetUnit := ← integer p.resetUnit
    clearByte := ← integer p.clearByte }

open Lean Meta Elab Tactic in
/-- As in `check_clang_read`, supply only reflexivity. Let the kernel
check the projection without also asking the elaborator to normalize
the decimal reader on symbolic input. -/
elab "check_batch_projection" : tactic => liftMetaTactic fun goal => do
  let some (_,lhs,_) := (← goal.getType).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl lhs)
  return []

private theorem projection (p : BatchRules) (limit : p.cursorLimitBits = 8)
    (word : p.cursorBits = 32) :
    fields (p.argument.tree false) (p.visit.tree false) (p.frame.tree false) = extracted p := by
  rcases p with ⟨bits,width,first,shift,mask,bias,base,unit,steps,reg,table,start,
    inclusive,reset,clear⟩
  dsimp only at limit word
  subst bits width
  cases inclusive <;> check_batch_projection

/-- Exact inverse on generated typed trees with the supported cursor
widths. The dispatch list and the literal values are arbitrary. This
theorem does not establish C representability of those values. -/
theorem read_iff (p : BatchRules) (limit : p.cursorLimitBits = 8) (word : p.cursorBits = 32)
    (arg visit frame : Tree) :
    read arg visit frame = some p ↔
      arg = p.argument.tree false ∧ visit = p.visit.tree false ∧ frame = p.frame.tree false := by
  refine ⟨sound,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  rw [read,projection p limit word]
  simp [extracted,integer_eq,steps_eq]

theorem round_trip :
    read (batchRules.argument.tree false) (batchRules.visit.tree false)
      (batchRules.frame.tree false) = some batchRules :=
  (read_iff batchRules rfl rfl _ _ _).mpr ⟨rfl,rfl,rfl⟩

theorem recovered : read importedArgument importedVisit importedFrame = some batchRules := by
  rw [batch_argument_source,batch_visit_source,deque_batch_source,round_trip]

/-- Arbitrary input trees yield the release rules precisely when each
one parses to the corresponding entry in the shared verifier table. -/
theorem release_iff (arg visit frame : Tree) :
    read arg visit frame = some batchRules ↔
      Clang.read arg = Dispatch.lookup "batch_argument" ∧
      Clang.read visit = Dispatch.lookup "batch_visit" ∧
      Clang.read frame = Dispatch.lookup "deque_batch" := by
  rw [BatchCode.argument.iff,BatchCode.visit.iff,BatchCode.frame.iff]
  constructor
  · intro ok
    rw [batch_argument_source,batch_visit_source,deque_batch_source]
    exact sound ok
  · rintro ⟨rfl,rfl,rfl⟩
    exact recovered

/-- Read the three bodies together so that scan and replay share
one set of cursor, ordinal and charging rules. -/
def selected : Option BatchRules := do
  let arg ← Dispatch.lookup "batch_argument"
  let visit ← Dispatch.lookup "batch_visit"
  let frame ← Dispatch.lookup "deque_batch"
  read (arg.tree false) (visit.tree false) (frame.tree false)

theorem selected_ok : selected = some batchRules := by
  obtain ⟨a,ha,ra⟩ := BatchCode.argument
  obtain ⟨v,hv,rv⟩ := BatchCode.visit
  obtain ⟨f,hf,rf⟩ := BatchCode.frame
  simp only [selected,ha,hv,hf,bind,Option.bind_some]
  rw [release_iff, ← Clang.sound ra, ← Clang.sound rv, ← Clang.sound rf,ha,hv,hf]
  exact ⟨ra,rv,rf⟩

def program := selected.get (Option.isSome_of_eq_some selected_ok)

theorem program_eq : program = batchRules := Option.get_of_eq_some _ selected_ok

end RegScript.CSource.BatchDecode
