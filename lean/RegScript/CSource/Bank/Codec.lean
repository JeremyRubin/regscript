import RegScript.CSource.Clang.Equality
import RegScript.CSource.Clang.Integer
import RegScript.DequeTrees

namespace RegScript.CSource.DeclaredBanks.Codec
open RestrictedC (SlotCodec SizeName)

set_option maxRecDepth 8192

private def byteStore : Tree → Option (Nat × Tree)
  | .node "BinaryOperator =:uint8_t" [.node "ArraySubscriptExpr:uint8_t" [_,i],
      .node "CStyleCastExpr IntegralCast:uint8_t" [v]] => return (← Tree.literal "int" i, v)
  | _ => none

private def layout : Tree → Option SlotCodec
  | .node _ [_,_,_,_,.node "CompoundStmt" [_,_,_,.node "IfStmt" [_,.node "CompoundStmt" [
      lo,hi,.node "CompoundAssignOperator +=:uint8_t *" [_,header]]],_,_]] => do
    let (a,_) ← byteStore lo
    let (b,.node "BinaryOperator >>:size_t" [_,bits]) ← byteStore hi | none
    return ⟨a,b,← Tree.literal "int" header,← Tree.literal "int" bits⟩
  | _ => none

/-- One size_t width must explain the conversions in both functions
and the size argument to memmove. -/
def targets : List (Bool × SizeName) :=
  [(false,.native),(false,.ulong),(true,.native),(true,.uint)]

def read (value store : Tree) : Option SlotCodec :=
  (layout store).filter fun p => targets.any fun (size32,name) =>
    value.same (p.valueTree size32) && store.same (p.storeTree size32 name)

theorem sound {value store : Tree} {p : SlotCodec} (ok : read value store = some p) :
    ∃ abi ∈ targets, value = p.valueTree abi.1 ∧ store = p.storeTree abi.1 abi.2 := by
  simp only [read,Option.filter_eq_some_iff,List.any_eq_true,Bool.and_eq_true,Tree.same_iff] at ok
  exact ok.2

deriving instance DecidableEq for SlotCodec

theorem round_trip (abi : Bool × SizeName) (supported : abi ∈ targets) :
    read (format.valueTree abi.1) (format.storeTree abi.1 abi.2) = some format := by
  have parsed : layout (format.storeTree abi.1 abi.2) = some format := by
    obtain ⟨sz,name⟩ := abi
    cases sz <;> cases name <;> decide +kernel
  simp only [read,Option.filter_eq_some_iff,List.any_eq_true,Bool.and_eq_true,Tree.same_iff]
  exact ⟨parsed,abi,supported,rfl,rfl⟩

end RegScript.CSource.DeclaredBanks.Codec
