import RegScript.CSource.Batch.Code
import RegScript.CSource.Clang.Equality
import RegScript.CSource.Batch.Projection

namespace RegScript.CSource.BatchDecode
open RestrictedC.Verifier.Batch
open RestrictedC.Verifier.Stack (cursor importedCursor rs_cursor_source)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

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

/-- The age arithmetic moved to the shared cursor helper. The directory
charges for the initial ages and the wrapper clears them once. -/
private def fields (arg visit frame access layout run : Tree) : Option BatchRules := do
  let .node _ [_,_,_,_,_,.node "CompoundStmt" [_,slot,_,_,_,_,adjust,_,_,_,_,_]] := access | none
  let .node "IfStmt" [_,.node "CompoundStmt" [word,_,delta,sign,_]] := adjust | none
  let .node "DeclStmt" [.node "VarDecl slot:unsigned int" [
    .node "BinaryOperator /:uint32_t" [.node "BinaryOperator -:uint32_t" [_,.node _ [base]],_]]] :=
      slot | none
  let .node "DeclStmt" [.node "VarDecl delta:int64_t" [.node _ [
    .node "BinaryOperator >>:uint32_t" [_,shift]]]] := delta | none
  let .node "IfStmt" [.node "BinaryOperator &:uint32_t" [_,.node _ [mask]],
    .node "BinaryOperator =:int64_t" [_,.node "BinaryOperator -:int64_t" [_,.node _ [bias]]]] :=
      sign | none
  let .node _ [_,_,_,.node "CompoundStmt" [_,_,_,_,_,_,_,_,_,_,endLayout]] := layout | none
  let .node "ReturnStmt" [.node _ [.node "BinaryOperator &&:int"
    [_,.node _ [.node "CallExpr:_Bool" [_,_,initUnits]]]]] := endLayout | none
  let .node _ [_,_,.node "CompoundStmt" [_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reset,_,_,_,_]] :=
    run | none
  let .node "IfStmt" [_,.node "CallExpr:void *" [_,_,clear,_]] := reset | none
  let .node _ [_,_,_,_,.node "CompoundStmt" [_,_,_,_,result]] := arg | none
  let .node "ReturnStmt" [.node _ [.node "BinaryOperator ||:int" [_,
    .node "BinaryOperator &&:int" [.node _ [.node "CallExpr:_Bool" [_,_,
      .node "BinaryOperator +:size_t" [.node _ [charge],units]]],_]]]] := result | none
  let .node _ [_,_,_,_,_,.node "CompoundStmt" [_,.node "WhileStmt" [_,
    .node "CompoundStmt" [_,_,.node "IfStmt" [_,.node "CompoundStmt" steps],
      .node "ForStmt" [reg,_,_,_,_],_]],_]] := visit | none
  let .node _ [_,_,_,.node "CompoundStmt" [_,_,_,_,_,_,_,table,_,_,_,loop,_,_,_]] := frame | none
  let .node "ForStmt" [ordinal,_,bound,_,.node "CompoundStmt" [_,_]] := loop | none
  return {
    cursorLimitBits := 8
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
    resetUnit := ← unit initUnits
    clearByte := ← Tree.literal "int" clear }

/-- The projected fields have to regenerate every node in the three
batch functions and all three functions responsible for cursor storage,
initialization and access. -/
def read (arg visit frame access layout run : Tree) :=
  (fields arg visit frame access layout run).filter fun p =>
    arg.same (p.argument.tree false) && visit.same (p.visit.tree false) &&
      frame.same (p.frame.tree false) && access.same ((cursor p).tree false) &&
      layout.same ((directory.layoutWith p).tree false) && run.same (p.run.tree false)

theorem sound {arg visit frame access layout run : Tree} {p : BatchRules}
    (ok : read arg visit frame access layout run = some p) :
    arg = p.argument.tree false ∧ visit = p.visit.tree false ∧ frame = p.frame.tree false ∧
    access = (cursor p).tree false ∧ layout = (directory.layoutWith p).tree false ∧
    run = p.run.tree false := by
  simpa only [Bool.and_eq_true, Tree.same_iff, and_assoc] using (Option.filter_eq_some_iff.mp ok).2

open RestrictedC.Verifier (Expr stmts)

private def machine : Expr := .param "m" "Machine *"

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

private theorem projection (p : BatchRules) (limit : p.cursorLimitBits = 8)
    (word : p.cursorBits = 32) :
    fields (p.argument.tree false) (p.visit.tree false) (p.frame.tree false)
      ((cursor p).tree false) ((directory.layoutWith p).tree false) (p.run.tree false) = extracted p := by
  rcases p with ⟨bits,width,first,shift,mask,bias,base,unit,steps,reg,table,start,
    inclusive,reset,clear⟩
  dsimp only at limit word
  subst bits width
  cases inclusive <;> check_batch_projection

/-- Exact inverse on generated typed trees with the supported cursor
widths. The dispatch list and the literal values are arbitrary. This
theorem does not establish C representability of those values. -/
theorem read_iff (p : BatchRules) (limit : p.cursorLimitBits = 8) (word : p.cursorBits = 32)
    (arg visit frame access layout run : Tree) :
    read arg visit frame access layout run = some p ↔
      arg = p.argument.tree false ∧ visit = p.visit.tree false ∧ frame = p.frame.tree false ∧
      access = (cursor p).tree false ∧ layout = (directory.layoutWith p).tree false ∧
      run = p.run.tree false := by
  refine ⟨sound,?_⟩
  rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [read,projection p limit word]
  simp [extracted,integer_eq,steps_eq]

theorem round_trip :
    read (batchRules.argument.tree false) (batchRules.visit.tree false)
      (batchRules.frame.tree false) ((cursor batchRules).tree false)
      (directory.layout.tree false) (runDequeProgram.tree false) = some batchRules :=
  (read_iff batchRules rfl rfl _ _ _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recovered :
    read importedArgument importedVisit importedFrame importedCursor importedLayout importedRun =
      some batchRules := by
  rw [batch_argument_source,batch_visit_source,deque_batch_source,rs_cursor_source,
    deque_layout_source,run_deque_program_source]
  exact round_trip

/-- Arbitrary input trees yield the release rules precisely when each
one parses to the corresponding entry in the shared verifier table. -/
theorem release_iff (arg visit frame access layout run : Tree) :
    read arg visit frame access layout run = some batchRules ↔
      Clang.read arg = Dispatch.lookup "batch_argument" ∧
      Clang.read visit = Dispatch.lookup "batch_visit" ∧
      Clang.read frame = Dispatch.lookup "deque_batch" ∧
      Clang.read access = Dispatch.lookup "rs_cursor" ∧
      Clang.read layout = Dispatch.lookup "deque_layout" ∧
      Clang.read run = Dispatch.lookup "run_deque_program" := by
  rw [BatchCode.argument.iff,BatchCode.visit.iff,BatchCode.frame.iff,
      BatchCode.cursor.iff,BatchCode.layout.iff,BatchCode.run.iff]
  constructor
  · intro ok
    rw [batch_argument_source,batch_visit_source,deque_batch_source,rs_cursor_source,
      deque_layout_source,run_deque_program_source]
    exact sound ok
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact recovered

/-- Read every body contributing to cursor, ordinal and charging rules. -/
def selected : Option BatchRules := do
  let arg ← Dispatch.lookup "batch_argument"
  let visit ← Dispatch.lookup "batch_visit"
  let frame ← Dispatch.lookup "deque_batch"
  let access ← Dispatch.lookup "rs_cursor"
  let layout ← Dispatch.lookup "deque_layout"
  let run ← Dispatch.lookup "run_deque_program"
  read (arg.tree false) (visit.tree false) (frame.tree false)
    (access.tree false) (layout.tree false) (run.tree false)

theorem selected_ok : selected = some batchRules := by
  obtain ⟨a,ha,ra⟩ := BatchCode.argument
  obtain ⟨v,hv,rv⟩ := BatchCode.visit
  obtain ⟨f,hf,rf⟩ := BatchCode.frame
  obtain ⟨c,hc,rc⟩ := BatchCode.cursor
  obtain ⟨l,hl,rl⟩ := BatchCode.layout
  obtain ⟨r,hr,rr⟩ := BatchCode.run
  simp only [selected,ha,hv,hf,hc,hl,hr,bind,Option.bind_some]
  rw [release_iff, ← Clang.sound ra, ← Clang.sound rv, ← Clang.sound rf,
    ← Clang.sound rc, ← Clang.sound rl, ← Clang.sound rr,ha,hv,hf,hc,hl,hr]
  exact ⟨ra,rv,rf,rc,rl,rr⟩

def program := selected.get (Option.isSome_of_eq_some selected_ok)

theorem program_eq : program = batchRules := Option.get_of_eq_some _ selected_ok

end RegScript.CSource.BatchDecode
