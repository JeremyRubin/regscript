import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Values.ValueALU
import RegScript.CPolicyBytes

set_option maxRecDepth 8192

namespace RegScript.NanoBase.ValueBytes
open Std.Tactic.BVDecide ValueProgram ShaMessage CompiledMerkle
open VM.CPolicyBytes

private def less (x y : BVExpr 10) : Bit :=
  .extract 10 1 (.bin (.append (.const 0#1) (.un .not x) rfl : BVExpr 11) .add
    (.append (.const 0#1) y rfl))

private theorem less_eq (x y : BVExpr 10) (a : BVExpr.Assignment) :
    flag a (less x y) = decide ((x.eval a).toNat < (y.eval a).toNat) := by
  unfold less flag
  simp only [BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,BVExpr.eval_const,BVExpr.eval_un,BVUnOp.eval_not,BVBinOp.eval_add]
  change _ = decide (x.eval a < y.eval a)
  exact BitFacts.lt _ _

def get (v : Row) (i : Fin 520) : ByteExpr :=
  HeaderFacts.select (less (.const (BitVec.ofNat 10 i.val)) (length v)) (atByte v i.val) (.const 0)

theorem get_eq (v : Row) (i : Fin 520) (a : BVExpr.Assignment) :
    byte a (get v i) = (read (v.eval a))[i.val]?.getD 0 := by
  have small : i.val<2^10 := by have := i.isLt;omega
  unfold get
  rw [byte,HeaderFacts.select_eq,less_eq, BVExpr.eval_const,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,←length_read]
  by_cases valid : i.val < (read (v.eval a)).length
  · simp [valid,read_at v a i.val valid,byte]
  · simp [valid]

def longest (x y : Row) := HeaderFacts.select (less (length x) (length y)) (length y) (length x)

theorem longest_eq (x y : Row) (a : BVExpr.Assignment) :
    ((longest x y).eval a).toNat = max (read (x.eval a)).length (read (y.eval a)).length := by
  rw [longest,HeaderFacts.select_eq,less_eq,length_read,length_read]
  split <;> simp_all [Nat.max_def] <;> omega

private def opByte (kind : Kind) (x y : ByteExpr) : ByteExpr :=
  match kind with
  | .xor => .bin x .xor y
  | .and => .bin x .and y
  | .or => .bin x .or y
  | .invert => .un .not x
  | .reverse => x

private theorem opByte_eq (kind : Kind) (x y : ByteExpr) (a : BVExpr.Assignment) :
    byte a (opByte kind x y) = byteAt kind.code (byte a x) (byte a y) := by
  cases kind <;> first | rfl | (apply UInt8.toBitVec_inj.mp; change ~~~(x.eval a) = (x.eval a) ^^^ 255#8; exact BitVec.xor_allOnes.symm)

def mapped (kind : Kind) (x y : Row) : Row :=
  sized (if kind.binary then longest x y else length x) fun i => opByte kind (get x i) (get y i)

theorem mapped_eq (kind : Kind) (x y : Row) (a : BVExpr.Assignment) (other : kind ≠ .reverse)
    (hx : (read (x.eval a)).length ≤ 520) (hy : (read (y.eval a)).length ≤ 520) :
    read ((mapped kind x y).eval a) = kind.output (read (x.eval a)) (read (y.eval a)) := by
  let xs := read (x.eval a)
  let ys := read (y.eval a)
  let size := if kind.binary then longest x y else length x
  have len : (size.eval a).toNat=(kind.output xs ys).length := by
    rw [output_length]; unfold size;split
    · exact longest_eq ..
    · exact (length_read ..).symm
  have fit : (size.eval a).toNat ≤ 520 := by rw [len,output_length];split <;> simp [Nat.max_le,hx,hy,xs,ys]
  rw [mapped,sized_eq _ _ a fit]
  apply List.ext_getElem
  · rw [List.length_take,List.length_ofFn]; exact (Nat.min_eq_left fit).trans len
  · intro i left right
    have hi : i < (size.eval a).toNat := by simpa only [len] using right
    have idx : i<520 := Nat.lt_of_lt_of_le hi fit
    simp only [List.getElem_take,List.getElem_ofFn,opByte_eq,get_eq]
    have byByte := output_byte kind xs ys i right
    rw [List.getElem?_eq_getElem right,if_neg other,Option.some.injEq] at byByte
    exact byByte.symm

private def reversed (x : Row) : List ByteExpr := List.ofFn fun i : Fin 520 => atByte x (519-i.val)

private def shift (x : Row) : BVExpr 13 := .append
  (.bin (.const 521#10) .add (.un .not (length x))) (.const 0#3) rfl

/-- Reverse the allocated payload wires once, then align the live prefix
with one variable shift. All byte positions share that shift. -/
def reverse (x : Row) : Row := make (length x)
  (.shiftRight (.extract 0 4160 (ByteOutput.pack (reversed x))) (shift x))

private theorem shift_eq (x : Row) (a : BVExpr.Assignment) (fit : (read (x.eval a)).length ≤ 520) :
    ((shift x).eval a).toNat = 8*(520-(read (x.eval a)).length) := by
  rw [length_read] at fit ⊢
  simp only [shift,BVExpr.eval_append,BVExpr.eval_bin,BVExpr.eval_un,BVExpr.eval_const,BVUnOp.eval_not,BVBinOp.eval_add,
    BitVec.toNat_append,BitVec.toNat_add,BitVec.toNat_not,Nat.shiftLeft_eq]
  change ((521+(1023-(BVExpr.eval a (length x)).toNat))%1024*8 ||| 0) = _
  rw [Nat.or_zero]
  omega

theorem byte_slice (v : Row) (n : BVExpr 10) (data : BVExpr 4160) (a : BVExpr.Assignment) (i : Nat)
    (h : v=make n data) :
    byte a (atByte v i) = UInt8.ofBitVec ((data.eval a).extractLsb' (8*i) 8) := by
  subst v
  apply UInt8.toBitVec_inj.mp
  change ((data.eval a ++ (n.eval a ++ 1#1)).extractLsb' (11+8*i) 8) = _
  rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
  congr 1;omega

private theorem indexed (xs : List ByteExpr) (a : BVExpr.Assignment) (k : Nat) (hk : k < xs.length) :
    ((ByteOutput.pack xs).eval a).extractLsb' (8*k) 8 = xs[k].eval a := by
  have h := congrArg (fun v : Bytes => v[k]?.getD 0) (ByteOutput.read_eq xs a)
  simpa [ByteOutput.read,List.getElem?_ofFn,hk,byte] using congrArg UInt8.toBitVec h

private theorem slice_shift (b : BitVec w) (s : BitVec 13) (i : Nat) :
    (b >>> s).extractLsb' (8*i) 8 = b.extractLsb' (s.toNat+8*i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [hj,BitVec.getLsbD_ushiftRight,Nat.add_assoc,Nat.add_comm]

theorem reverse_eq (x : Row) (a : BVExpr.Assignment) (fit : (read (x.eval a)).length ≤ 520) :
    read ((reverse x).eval a) = (read (x.eval a)).reverse := by
  let xs := read (x.eval a)
  have len : (read ((reverse x).eval a)).length = xs.length := by rw [length_read,reverse,length_make,←length_read]
  apply List.ext_getElem
  · rw [len,List.length_reverse]
  · intro i hi _
    have live : i < xs.length := len ▸ hi
    let k := 520-xs.length+i
    have bound : k<520 := by dsimp [k,xs] at *; omega
    have source : 519-k = xs.length-1-i := by dsimp [k,xs] at *; omega
    have addr : ((shift x).eval a).toNat+8*i = 8*k := by rw [shift_eq x a fit]; unfold k xs;omega
    have hs : k < (reversed x).length := by simpa [reversed] using bound
    rw [read_at _ _ _ hi,reverse,byte_slice _ _ _ _ _ rfl,BVExpr.eval_shiftRight,slice_shift,addr,BVExpr.eval_extract,
        BitVec.extractLsb'_extractLsb'_of_le (by omega : 8*k+8≤4160),indexed _ _ _ hs]
    simp only [reversed,List.getElem_ofFn]
    change byte a (atByte x (519-k)) = _
    rw [source,←read_at x a _ (by omega : xs.length-1-i<xs.length)]
    simp [xs,List.getElem_reverse]

def output (kind : Kind) (x y : Row) : Row := if kind=.reverse then reverse x else mapped kind x y

theorem output_eq (kind : Kind) (x y : Row) (a : BVExpr.Assignment)
    (hx : (read (x.eval a)).length ≤ 520) (hy : (read (y.eval a)).length ≤ 520) :
    read ((output kind x y).eval a) = kind.output (read (x.eval a)) (read (y.eval a)) := by
  unfold output;split
  · next h => subst kind; exact reverse_eq x a hx
  · next h => exact mapped_eq _ _ _ _ h hx hy

end RegScript.NanoBase.ValueBytes
