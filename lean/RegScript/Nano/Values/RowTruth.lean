import RegScript.ReleaseWords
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
  · have bits : (length x).eval a ^^^ (length y).eval a≠0 := by bv_normalize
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

/-- Zero padding preserves the packed nonzero-byte test. -/
def truth (x : Row) : Bit := .un .not (allZero (bytes x))

theorem truth_eq (x : Row) (a : BVExpr.Assignment) (fit : (read (x.eval a)).length≤520) :
    flag a (truth x)=ReleaseWords.truth (read (x.eval a)) := by
  simp only [truth,flag,BVExpr.eval_un,BVUnOp.eval_not,BitVec.getLsbD_not]
  change (!(flag a (allZero (bytes x)))) = _
  rw [allZero_eq,bytes_eq,padSpec _ fit]
  simp [ReleaseWords.truth]

/-- A raw ten-bit length can exceed the physical row. Reads beyond
the last payload byte extract only zeros, so the same test still works. -/
theorem any_eq (x : Row) (a : BVExpr.Assignment) :
    flag a (truth x) = (read (x.eval a)).any (· != 0) := by
  let xs := read (x.eval a)
  have pad : padded xs = padded (xs.take 520) := by
    unfold padded
    apply congrArg
    funext i
    simp [i.isLt]
  have tail : (xs.drop 520).any (· != 0) = false := by
    rw [List.any_eq_false]
    intro b mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    rw [List.getElem_drop]
    have zero : (x.eval a).extractLsb' (11+8*(520+i)) 8 = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_of_ge _ _ (by change 4171 ≤ _; omega)]
      simp
    simp [xs,ValueProgram.read,zero]
  have take : xs.any (· != 0) = (xs.take 520).any (· != 0) := by
    conv => lhs; rw [← List.take_append_drop 520 xs,List.any_append,tail,Bool.or_false]
  simp only [truth,flag,BVExpr.eval_un,BVUnOp.eval_not,BitVec.getLsbD_not]
  change (!(flag a (allZero (bytes x)))) = xs.any (· != 0)
  rw [allZero_eq,bytes_eq,pad,padSpec _ (by simp [Nat.min_le_left]),take,List.any_eq_not_all_not]
  simp [bne]

end RegScript.NanoBase.RowTruth
