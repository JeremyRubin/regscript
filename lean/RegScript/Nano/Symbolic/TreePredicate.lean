import RegScript.Nano.Symbolic.TreeWord

namespace RegScript.NanoBase.WordSchedule.Tree
open Std.Tactic.BVDecide

private def negate {p} (a : Unit → Code (.pred p)) : Code (.pred (.not p)) :=
  unary a (fun i => ⟨1,"not",i,0,true⟩) (by
    intro ns i h
    simp [decodeRow, predRow, getPred, h, guard])

private def gate {p q} (op : Gate) (a : Unit → Code (.pred p)) (b : Unit → Code (.pred q)) :
    Code (.pred (.gate op p q)) :=
  let name := match op with
    | .and => "and" | .or => "or" | .xor => "xor" | .beq => "eq"
  binary a b (fun i j => ⟨1,name,i,j,true⟩) (by
    intro ns i j hi hj
    cases op <;> simp [name, decodeRow, predRow, getPred, hi, hj, guard])

def predicate : (p : BVLogicalExpr) → Code (.pred (expand p))
  | .const b => atom ⟨1,"const",b.toNat,0,true⟩ (by intro ns; cases b <;> rfl)
  | .literal (.getLsbD x k) =>
    unary (fun _ => word x) (fun i => ⟨1,"extract",i,k,true⟩) (by
      intro ns i hi
      simp [decodeRow, predRow, getWord, hi, guard, wordNode, expand])
  | .literal (.bin x op y) =>
    let name := match op with | .eq => "eq" | .ult => "ult"
    binary (fun _ => word x) (fun _ => word y) (fun i j => ⟨1,name,i,j,true⟩) (by
      intro ns i j hi hj
      cases op <;> simp [name, decodeRow, predRow, getWord, hi, hj, guard, wordNode,
        Word.atWidth, expand])
  | .not p => negate (fun _ => predicate p)
  | .gate op p q => gate op (fun _ => predicate p) (fun _ => predicate q)
  | .ite c p q =>
    gate .or (fun _ => gate .and (fun _ => predicate c) (fun _ => predicate p))
      (fun _ => gate .and (fun _ => negate (fun _ => predicate c)) (fun _ => predicate q))

/-- Number of rows in an unshared postorder traversal, after lowering ITEs. -/
def rowBound (p : BVLogicalExpr) := (predicate p).count ()

def emit (p : BVLogicalExpr) : Nat × Array Row :=
  let rs := (predicate p).emit #[]
  (rs.size-1,rs)

theorem emit_eq (p : BVLogicalExpr) :
    reconstruct (emit p).1 (emit p).2 = some (expand p) ∧
      (emit p).2.size = rowBound p := by
  obtain ⟨ns, h, _, size, v, _⟩ := (predicate p).correct #[] #[] rfl rfl
  constructor
  · simp only [emit, reconstruct, h]
    simp [getPred, v]
  · simpa [emit, rowBound] using size

end RegScript.NanoBase.WordSchedule.Tree
