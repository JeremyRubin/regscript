import RegScript.Nano.Values.ValueBytes

set_option maxRecDepth 8192

namespace RegScript.NanoBase.RowTruth
open Std.Tactic.BVDecide CompiledMerkle ValueProgram ShaMessage

private def padded (xs : Bytes) : Bytes := List.ofFn fun i : Fin 520 => xs[i.val]?.getD 0
private def bytes (x : Row) : List ByteExpr := List.ofFn (ValueBytes.get x)

private theorem bytes_eq (x : Row) (a : BVExpr.Assignment) : (bytes x).map (byte a)=padded (read (x.eval a)) := by
  apply List.ext_getElem
  · simp only [padded,bytes,List.length_map,List.length_ofFn]
  · intro i hi _
    simp only [bytes,padded,List.getElem_map,List.getElem_ofFn,ValueBytes.get_eq]

private theorem samePadded (xs ys : Bytes) (hx : xs.length≤520) (hy : ys.length≤520) :
    (xs.length == ys.length && padded xs == padded ys)=(xs==ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨length,rows⟩
    apply List.ext_getElem length
    intro i ix iy
    have fit : i<520 := by omega
    have at_ := congrArg (fun v : Bytes => v[i]?.getD 0) rows
    simpa only [padded,List.getElem?_ofFn,dif_pos fit,Option.getD_some,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy] using at_
  · rintro rfl;exact ⟨rfl,rfl⟩

private def sameLength (x y : Row) : Bit :=
  .un .not (Field.nonzero (.bin (length x) .xor (length y)))

private theorem sameLength_eq (x y : Row) (a : BVExpr.Assignment) :
    flag a (sameLength x y) = ((read (x.eval a)).length == (read (y.eval a)).length) := by
  simp only [sameLength,flag,BVExpr.eval_un,BVUnOp.eval_not,BitVec.getLsbD_not]
  change (!((Field.nonzero (.bin (length x) .xor (length y))).eval a).getLsbD 0)=_
  rw [Field.nonzero_eq,length_read,length_read]
  simp only [Field.nat,BVExpr.eval_bin,BVBinOp.eval_xor]
  by_cases h : (length x).eval a=(length y).eval a
  · simp [h]
  · have bits : (length x).eval a ^^^ (length y).eval a≠0 := by bv_decide
    have nonzero : ((length x).eval a ^^^ (length y).eval a).toNat≠0 := fun zero => bits (BitVec.toNat_inj.mp zero)
    have len : ((length x).eval a).toNat≠((length y).eval a).toNat := fun eq => h (BitVec.toNat_inj.mp eq)
    rw [beq_eq_false_iff_ne.mpr len]; exact congrArg Bool.not (decide_eq_true nonzero)

def equalRows (x y : Row) : Bit := band (sameLength x y) (CompiledMerkle.equal (bytes x) (bytes y))

theorem equalRows_eq (x y : Row) (a : BVExpr.Assignment)
    (hx : (read (x.eval a)).length≤520) (hy : (read (y.eval a)).length≤520) :
    flag a (equalRows x y) = (read (x.eval a) == read (y.eval a)) := by
  rw [equalRows,band_eq,sameLength_eq,equal_eq,bytes_eq,bytes_eq,samePadded _ _ hx hy]

private def allZero : List ByteExpr → Bit
  | [] => .const 1
  | b::bs => band (same b (.const 0)) (allZero bs)

private theorem allZero_eq (bs : List ByteExpr) (a : BVExpr.Assignment) :
    flag a (allZero bs) = (bs.map (byte a)).all (· == 0) := by
  induction bs with
  | nil => simp [allZero,flag]
  | cons b bs ih => rw [allZero,band_eq,same_eq,ih];rfl

private theorem padSpec (xs : Bytes) (fit : xs.length≤520) :
    padded xs=xs ++ List.replicate (520-xs.length) 0 := by
  apply List.ext_getElem
  · simp only [padded,List.length_ofFn,List.length_append,List.length_replicate];omega
  · intro i _ _
    simp only [padded,List.getElem_ofFn]
    by_cases live : i<xs.length
    · rw [List.getElem_append_left live,List.getElem?_eq_getElem live];rfl
    · rw [List.getElem_append_right (Nat.le_of_not_gt live),List.getElem?_eq_none (Nat.le_of_not_gt live)]
      simp

/-- Bitcoin negative zero has only the high bit of the final byte set.
Read that byte first in the reversed live row and check all others. -/
def truth (x : Row) : Bit :=
  let r := ValueBytes.reverse x
  let head := ValueBytes.get r 0
  let exempt := BVExpr.bin (same head (.const 0)) .or (same head (.const 128))
  .un .not (band exempt (allZero ((bytes r).drop 1)))

private theorem script (xs : Bytes) :
    scriptTruthy xs = !((xs.reverse[0]?.getD 0 == 0 || xs.reverse[0]?.getD 0 == 128) && (xs.reverse.drop 1).all (· == 0)) := by
  unfold scriptTruthy
  rw [←List.all_reverse (l:=xs)]
  cases xs.reverse with
  | nil => rfl
  | cons b bs =>
    by_cases h : b=128
    · subst b;simp
    · simp [h,List.all_cons,beq_eq_false_iff_ne.mpr h]

private theorem dropZero (xs : Bytes) (fit : xs.length≤520) :
    ((padded xs).drop 1).all (· == 0) = (xs.drop 1).all (· == 0) := by
  rw [padSpec xs fit]
  cases xs with
  | nil => simp
  | cons b bs => simp

theorem truth_eq (x : Row) (a : BVExpr.Assignment) (fit : (read (x.eval a)).length≤520) :
    flag a (truth x)=scriptTruthy (read (x.eval a)) := by
  let r := ValueBytes.reverse x
  have rev : read (r.eval a)=(read (x.eval a)).reverse := ValueBytes.reverse_eq x a fit
  simp only [truth,flag,BVExpr.eval_un,BVUnOp.eval_not,BitVec.getLsbD_not]
  change (!(flag a (band _ _))) = _
  rw [band_eq,allZero_eq,List.map_drop,bytes_eq,dropZero _ (rev ▸ (by simpa using fit))]
  have either (p q : Bit) : flag a (.bin p .or q) = (flag a p || flag a q) := by simp [flag]
  rw [either,same_eq,same_eq,ValueBytes.get_eq,show byte a (.const 0)=0 from rfl,show byte a (.const 128)=128 from rfl,rev,script]
  rfl

end RegScript.NanoBase.RowTruth
