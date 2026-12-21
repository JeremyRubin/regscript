import RegScript.Nano.Values.RowWord
import RegScript.Nano.Values.ValueBytes

namespace RegScript.NanoBase.RowWord
open Std.Tactic.BVDecide CompiledMerkle ValueProgram ShaMessage

def tail (w : Word) : Word := .extract 8 64 w

theorem tail_eq (w : Word) (a : BVExpr.Assignment) : ((tail w).eval a).toNat=(w.eval a).toNat/256 := by
  simp only [tail,BVExpr.eval_extract,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by have := (w.eval a).isLt;omega)

def cons (b : ByteExpr) (x : Row) : Row :=
  make (.bin (length x) .add (.const 1)) (.append (.extract 11 4152 x) b rfl)

theorem cons_eq (b : ByteExpr) (x : Row) (a : BVExpr.Assignment) (fits : (read (x.eval a)).length<520) :
    read ((cons b x).eval a)=byte a b::read (x.eval a) := by
  have inside : ((length x).eval a).toNat<520 := length_read x a ▸ fits
  have len : (read ((cons b x).eval a)).length=(read (x.eval a)).length+1 := by
    simp only [length_read,cons,length_make,BVExpr.eval_bin,BVBinOp.eval_add,BVExpr.eval_const,BitVec.toNat_add]
    change (((length x).eval a).toNat+1)%1024=((length x).eval a).toNat+1
    exact Nat.mod_eq_of_lt (by omega)
  apply List.ext_getElem (by simpa using len)
  intro i h hi
  rw [read_at _ _ _ h,ValueBytes.byte_slice (cons b x) _ _ a _ rfl]
  cases i with
  | zero =>
    simp only [BVExpr.eval_append,Nat.mul_zero,BitVec.extractLsb'_append_eq_right,List.getElem_cons_zero,byte]
  | succ j =>
    have room : j<(read (x.eval a)).length := by omega
    rw [List.getElem_cons_succ,read_at x a j room]
    apply UInt8.toBitVec_inj.mp
    change (((x.eval a).extractLsb' 11 4152 ++ b.eval a).extractLsb' (8*(j+1)) 8) = (x.eval a).extractLsb' (11+8*j) 8
    rw [BitVec.extractLsb'_append_eq_of_le (by omega),show 8*(j+1)-8=8*j by omega]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [hk,show 8*j+k<4152 by omega,Nat.add_assoc]

def magnitude (w : Word) : Nat → Row
  | 0 => literal []
  | d+1 => HeaderFacts.select (Field.nonzero w) (cons (.extract 0 8 w) (magnitude (tail w) d)) (literal [])

theorem divFit (v d : Nat) (bound : v<256^(d+1)) : v/256<256^d := by
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  simpa [Nat.pow_succ] using bound

theorem magLength (v d : Nat) (fit : v<256^d) : (ReleaseWords.magnitudeLE v).length≤d := by
  induction d generalizing v with
  | zero =>
    have zero : v=0 := by simpa using fit
    simp [zero,ReleaseWords.magnitudeLE]
  | succ d ih =>
    rw [ReleaseWords.magnitudeLE.eq_def]
    split
    · simp
    · simpa using ih (v/256) (divFit v d fit)

theorem magnitude_eq (w : Word) (a : BVExpr.Assignment) (d : Nat) (room : d≤8) (fit : (w.eval a).toNat<256^d) :
    read ((magnitude w d).eval a) = ReleaseWords.magnitudeLE (w.eval a).toNat := by
  induction d generalizing w with
  | zero =>
    have h : (w.eval a).toNat=0 := by simpa using fit
    rw [magnitude,literal_eq _ _ (by decide),h,ReleaseWords.magnitudeLE.eq_def,if_pos rfl]
  | succ d ih =>
    have smaller := divFit _ _ fit
    have recursive := ih (tail w) (by omega) ((tail_eq w a).symm ▸ smaller)
    rw [tail_eq w a] at recursive
    have cap : (read ((magnitude (tail w) d).eval a)).length<520 := by rw [recursive];have := magLength _ _ smaller;omega
    rw [magnitude,HeaderFacts.select_eq,flag,Field.nonzero_eq,ReleaseWords.magnitudeLE.eq_def]
    by_cases nz : (w.eval a).toNat=0
    · simp only [Field.nat,nz,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,if_true]
      exact literal_eq _ _ (by decide)
    · simp only [Field.nat,nz,ne_eq,not_false_eq_true,decide_true,if_true,if_false]
      rw [cons_eq _ _ _ cap,recursive];rfl

end RegScript.NanoBase.RowWord
