import RegScript.CSource.Memory.Byte
import RegScript.CSource.Clang.Equality
import RegScript.OperandTrees

namespace RegScript.CSource.Site
open RestrictedC (SiteWrite selectSiteTree)

private def store : Tree → Option SiteWrite
  | .node "BinaryOperator =:uint32_t" [_,_] => some .setPosition
  | .node "BinaryOperator =:uint8_t" [_,value] => .setFlags <$> Memory.byte value
  | _ => none

private def stores : Tree → Option (List SiteWrite)
  | .node _ [_,_,.node "CompoundStmt" [.node "IfStmt" [_,.node "CompoundStmt" body]]] =>
    body.mapM store
  | _ => none

/-- Recheck the condition, destination fields and operand types as well
as the order of stores. -/
def read (t : Tree) := (stores t).filter fun ops => t.same (selectSiteTree ops)

private theorem store_round_trip (op : SiteWrite) : store op.tree = some op := by
  cases op with
  | setPosition => rfl
  | setFlags b =>
    change SiteWrite.setFlags <$> Memory.byte (Memory.byteTree b) = _
    rw [Memory.byte_round_trip]; rfl

theorem read_iff (t : Tree) (ops : List SiteWrite) :
    read t = some ops ↔ t = selectSiteTree ops := by
  simp only [read,Option.filter_eq_some_iff,Tree.same_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  subst t
  change (ops.map SiteWrite.tree).mapM store = some ops
  induction ops with
  | nil => rfl
  | cons op ops ih => rw [List.map_cons,List.mapM_cons,store_round_trip,ih]; rfl

end RegScript.CSource.Site
