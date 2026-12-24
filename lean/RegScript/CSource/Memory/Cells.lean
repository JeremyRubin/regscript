import RegScript.CSource.Clang.Equality
import RegScript.CellTrees

namespace RegScript.CSource.Cells
open RestrictedC (CellBound CellLimit CellStep SizeName residentTree readCellTree writeCellTree)

private def bound : Tree → Option CellBound
  | .node "ImplicitCastExpr IntegralCast:unsigned int" [_] => some .registers
  | .node "ImplicitCastExpr LValueToRValue:unsigned int" [_] => some .residentSlots
  | _ => none

private def bounds : Tree → Option (CellBound × CellBound)
  | .node _ [_,_,.node "CompoundStmt" [.node "ReturnStmt" [
      .node "ImplicitCastExpr IntegralToBoolean:_Bool" [.node "BinaryOperator ||:int" [
        .node "BinaryOperator <:int" [_,a],.node "BinaryOperator <:int" [_,b]]]]]] =>
    return (← bound a, ← bound b)
  | _ => none

def resident (t : Tree) := (bounds t).filter fun pair => t.same (residentTree pair)

theorem resident_iff (t : Tree) (pair : CellBound × CellBound) :
    resident t = some pair ↔ t = residentTree pair := by
  simp only [resident,Option.filter_eq_some_iff,Tree.same_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  subst t
  obtain ⟨a,b⟩ := pair
  cases a <;> cases b <;> rfl

private def limit : Tree → Option CellLimit
  | .node "BinaryOperator >:int" [_,_] => some .exceeds
  | .node "BinaryOperator >=:int" [_,_] => some .reaches
  | _ => none

private def step : Tree → Option CellStep
  | .node "IfStmt" [.node "CallExpr:_Bool" _,_,_] => some .address
  | .node "IfStmt" [test,_,_] => .transfer <$> limit test
  | .node "BinaryOperator =:uint16_t" [_,_] => some .setLength
  | .node "ReturnStmt" [.node _ [.node "IntegerLiteral 0:int" []]] => some (.ret false)
  | .node "ReturnStmt" [.node _ [.node "IntegerLiteral 1:int" []]] => some (.ret true)
  | _ => none

private def fields (load store : Tree) : Option (CellLimit × List CellStep) := do
  let .node _ [_,_,_,.node "CompoundStmt" [_,_,_,_,.node "IfStmt" [test,_],_,_]] := load | none
  let .node _ [_,_,_,.node "CompoundStmt" (_::_::_::ops)] := store | none
  return (← limit test, ← ops.mapM step)

/-- Recover the fetch comparison and all store steps independently.
The two declarations must agree on the size_t conversions. -/
def read (load store : Tree) := (fields load store).filter fun p =>
  SizeName.targets.any fun (size32,name) =>
    load.same (readCellTree p.1 size32) && store.same (writeCellTree p.2 size32 name)

private theorem step_inverse (sz : Bool) (name : SizeName) (op : CellStep) :
    step (op.tree sz name) = some op := by
  cases op with
  | transfer c => cases c <;> rfl
  | ret b => cases b <;> rfl
  | _ => rfl

theorem read_iff (load store : Tree) (c : CellLimit) (ops : List CellStep) :
    read load store = some (c,ops) ↔ ∃ abi ∈ SizeName.targets,
      load = readCellTree c abi.1 ∧ store = writeCellTree ops abi.1 abi.2 := by
  simp only [read,Option.filter_eq_some_iff,List.any_eq_true,Bool.and_eq_true,Tree.same_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨⟨sz,name⟩,_,rfl,rfl⟩ := h
  have body : (ops.map (CellStep.tree sz name)).mapM step = some ops := by
    induction ops with
    | nil => rfl
    | cons op tail ih => rw [List.map_cons,List.mapM_cons,step_inverse,ih]; rfl
  cases c <;>
    change (do let steps ← (ops.map (CellStep.tree sz name)).mapM step
               pure (_,steps) : Option (CellLimit × List CellStep)) = _ <;>
    rw [body] <;> rfl

end RegScript.CSource.Cells
