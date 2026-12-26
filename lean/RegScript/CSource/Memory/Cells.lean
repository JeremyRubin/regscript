import RegScript.CSource.Clang.Equality
import RegScript.CellTrees

namespace RegScript.CSource.Cells
open RestrictedC (CellLimit CellStep SizeName readCellTree writeCellTree)

private def limit : Tree → Option CellLimit
  | .node "BinaryOperator >:int" [_,_] => some .exceeds
  | .node "BinaryOperator >=:int" [_,_] => some .reaches
  | _ => none

private def step : Tree → Option CellStep
  | .node "DeclStmt" [.node "VarDecl data:uint8_t *" [_]] => some .address
  | .node "IfStmt" [test,_,_] => .transfer <$> limit test
  | .node "BinaryOperator =:uint16_t" [_,_] => some .setLength
  | .node "ReturnStmt" [.node _ [.node "IntegerLiteral 0:int" []]] => some (.ret false)
  | .node "ReturnStmt" [.node _ [.node "IntegerLiteral 1:int" []]] => some (.ret true)
  | _ => none

private def fields (load store : Tree) : Option (CellLimit × List CellStep) := do
  let .node _ [_,_,_,.node "CompoundStmt" [_,_,_,_,.node "IfStmt" [test,_],_,_]] := load | none
  let .node _ [_,_,_,.node "CompoundStmt" (_::_::ops)] := store | none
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
