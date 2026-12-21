import RegScript.Nano.Directory.Bank
import RegScript.Nano.Storage.PinnedWord

namespace RegScript.NanoBase.ScanSpace
open Std.Tactic.BVDecide CompiledMerkle

/-- Store only the free-byte range observable by BATCH. The input is
the actual directory arena end, including when it exceeds capacity. -/
def expression : BVExpr 32 :=
  let used : BVExpr 32 := .var 0
  let diff := BVExpr.bin (.const 520001) .add (.un .not used)
  CurveRoot.pick (DirectoryBank.le32 used 518980) (.const 1020)
    (CurveRoot.pick (DirectoryBank.le32 used 520000) diff (.const 0))

theorem expression_eq (x : BitVec 32) :
    (expression.eval (.leaf ⟨x⟩)).toNat = min (520000-x.toNat) 1020 := by
  have pick (b : Bit) (p q : BVExpr 32) (a : BVExpr.Assignment) : (CurveRoot.pick b p q).eval a = if flag a b then p.eval a else q.eval a := CurveRoot.pick_eq ..
  unfold expression
  rw [pick,DirectoryBank.le32_eq]
  simp only [BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get,BitVec.setWidth_eq,decide_eq_true_eq]
  rw [show (518980 : BitVec 32).toNat=518980 by decide]
  by_cases plenty : x.toNat≤518980
  · rw [if_pos plenty]; change 1020=min _ 1020; omega
  · rw [if_neg plenty,pick,DirectoryBank.le32_eq]
    simp only [BVExpr.eval_var,BVExpr.Assignment.get,Lean.RArray.get,BitVec.setWidth_eq,decide_eq_true_eq]
    rw [show (520000 : BitVec 32).toNat=520000 by decide]
    by_cases fits : x.toNat≤520000
    · rw [if_pos fits]
      change (520001#32 + ~~~x).toNat = _
      rw [BitVec.toNat_add,BitVec.toNat_not]
      change (520001+(4294967295-x.toNat))%4294967296 = _
      rw [show 520001+(4294967295-x.toNat)=520000-x.toNat+4294967296 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [if_neg fits]; change 0=min _ 1020; omega

end RegScript.NanoBase.ScanSpace
