import RegScript.Nano.Circuit.BitFacts
import Std.Tactic.BVDecide
import RegScript.Nano.Circuit.CircuitWord
import RegScript.PooledEntry

namespace RegScript.NanoBase.EntryProgram
open Std.Tactic.BVDecide

/-- Public extents of the four possible witness items. A missing annex
and a present empty annex are distinguishable. -/
structure Shape where
  streamLength : Nat
  transmittedLength : Nat
  controlLength : Nat
  annexLength : Option Nat

private def item (n : Nat) := n + if n < 253 then 1 else if n ≤ 65535 then 3 else 5

def Shape.physical (s : Shape) : Nat :=
  1 + item s.streamLength + item s.transmittedLength + item s.controlLength + s.annexLength.elim 0 item

def Shape.usable (s : Shape) := s.physical ≤ 4000000 && s.controlLength ≤ 4097 && s.controlLength % 32 == 1

def limit (s : Shape) := min 4000000 (16*s.physical)

private def wide (x : BVExpr w) : BVExpr (1+w) := .append (.const 0#1) x rfl
private def diff (x y : BVExpr w) : BVExpr w := .bin x .add (.bin (.un .not y) .add (.const 1))

private def le (x y : BVExpr w) : BVExpr 1 :=
  .un .not (.extract w 1 (.bin (wide (.un .not y)) .add (wide x)))

private def same (x : BVExpr 8) (b : UInt8) : BVExpr 1 :=
  .un .not (.extract 8 1 (.bin (wide (.bin x .xor (.const b.toBitVec))) .add (.const 255#9)))

private def band (x y : BVExpr 1) : BVExpr 1 := .bin x .and y

/-- The funded word is the high bit. Spent occupies bits 32–63 and
remaining bits 0–31. All 65 pins are zero on any failed check. -/
def result (s : Shape) (controlHead annexHead : BVExpr 8) (decoded ticks directory : BVExpr 32) : BVExpr 65 :=
  if !s.usable then .const 0 else
    let annex := if s.annexLength.isSome then same annexHead 0x50 else .const 1
    let ceil := BVExpr.extract 3 32 (.bin (wide decoded) .add (.const 7))
    let cost := BVExpr.bin (wide ceil) .add (wide directory)
    let admissible := band (same controlHead 0xdb) (band annex
      (band (le decoded (.const (BitVec.ofNat 32 (limit s)))) (le ticks (.const 16000000))))
    let funded := band admissible (le cost (wide ticks))
    let spent := BVExpr.extract 0 32 cost
    let receipt : BVExpr 65 := .append (.const 1#1) (.append spent (diff ticks spent) rfl) rfl
    .bin receipt .and (.replicate 65 funded rfl)

def expected (s : Shape) (control annex : UInt8) (decoded ticks directory : Nat) : BitVec 65 :=
  let cost := (decoded+7)/8 + directory
  if s.usable && control == 0xdb && (!s.annexLength.isSome || annex == 0x50) &&
      decoded ≤ limit s && ticks ≤ 16000000 && cost ≤ ticks then
    (1#1 ++ (BitVec.ofNat 32 cost ++ BitVec.ofNat 32 (ticks-cost)))
  else 0

/-- Word expression used by the physical admission port with a live
directory charge. Its gate count depends only on public witness widths. -/
def fundedExpression (s : Shape) := result s (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

def fundedSize (s : Shape) := (Circuit.wordProgram (fundedExpression s)).size

private theorem same_eq (x : BVExpr 8) (c : UInt8) (a : BVExpr.Assignment) :
    ((same x c).eval a).getLsbD 0 = (x.eval a == c.toBitVec) := by
  simp only [same,wide,BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,
    BVExpr.eval_const,BVUnOp.eval_not,BVBinOp.eval_add,BVBinOp.eval_xor]
  exact BitFacts.same _ _

private theorem le32_eq (x y : BVExpr 32) (a : BVExpr.Assignment) :
    ((le x y).eval a).getLsbD 0 = decide ((x.eval a).toNat ≤ (y.eval a).toNat) := by
  change _ = decide (x.eval a ≤ y.eval a)
  simp only [le,wide,BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,
    BVExpr.eval_const,BVUnOp.eval_not,BVBinOp.eval_add]; exact BitFacts.le _ _

private theorem le33_eq (x y : BVExpr 33) (a : BVExpr.Assignment) :
    ((le x y).eval a).getLsbD 0 = decide ((x.eval a).toNat ≤ (y.eval a).toNat) := by
  change _ = decide (x.eval a ≤ y.eval a)
  simp only [le,wide,BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,
    BVExpr.eval_const,BVUnOp.eval_not,BVBinOp.eval_add]; exact BitFacts.le _ _

private theorem band_eq (x y : BVExpr 1) (a : BVExpr.Assignment) : ((band x y).eval a).getLsbD 0 =
    ((x.eval a).getLsbD 0 && (y.eval a).getLsbD 0) := by simp [band]

theorem result_eq (s : Shape) (control annex : BVExpr 8) (decoded ticks directory : BVExpr 32)
    (a : BVExpr.Assignment) :
    (result s control annex decoded ticks directory).eval a =
      expected s ⟨control.eval a⟩ ⟨annex.eval a⟩ (decoded.eval a).toNat (ticks.eval a).toNat (directory.eval a).toNat := by
  let dn := (decoded.eval a).toNat
  let tn := (ticks.eval a).toNat
  let dir := (directory.eval a).toNat
  let ceil : BVExpr 32 := .extract 3 32 (.bin (wide decoded) .add (.const 7))
  let cost : BVExpr 33 := .bin (wide ceil) .add (wide directory)
  let spent : BVExpr 32 := .extract 0 32 cost
  have wide_eq (x : BVExpr 32) : ((wide x).eval a).toNat = (x.eval a).toNat := by
    change (0#1 ++ x.eval a).toNat = _
    rw [BitVec.toNat_append]
    simp
  have dBound : dn < 2^32 := (decoded.eval a).isLt
  have tBound : tn < 2^32 := (ticks.eval a).isLt
  have dirBound : dir < 2^32 := (directory.eval a).isLt
  have entry : (ceil.eval a).toNat = (dn+7)/8 := by
    simp only [ceil,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_const,BVBinOp.eval_add,
      BitVec.extractLsb'_toNat,BitVec.toNat_add,wide_eq]
    rw [show (7 : BitVec 33).toNat = 7 by decide]
    change (((dn+7)%2^33) >>> 3)%2^32 = _
    rw [Nat.shiftRight_eq_div_pow]; omega
  have total : (cost.eval a).toNat = (dn+7)/8+dir := by
    simp only [cost,BVExpr.eval_bin,BVBinOp.eval_add,BitVec.toNat_add,wide_eq,entry]
    exact Nat.mod_eq_of_lt (by change (dn+7)/8+dir < 2^33; omega)
  have low : spent.eval a = BitVec.ofNat 32 ((dn+7)/8+dir) := by
    apply BitVec.toNat_inj.mp
    simp [spent,total]
  have lim : limit s < 2^32 := Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)
  have mask (r : BitVec 65) (x : BitVec 1) : r &&& x.replicate 65 = if x.getLsbD 0 then r else 0 := by
    rw [BitFacts.mask]
    split
    · exact BitVec.and_allOnes
    · simp
  by_cases ok : s.usable = true
  · simp only [result,ok,Bool.not_true,Bool.false_eq_true,if_false,BVExpr.eval_bin,BVBinOp.eval_and,
      BVExpr.eval_replicate,mask,band_eq,same_eq,le32_eq,le33_eq]
    have aBit : ((if s.annexLength.isSome then same annex 0x50 else BVExpr.const (1 : BitVec 1)).eval a).getLsbD 0 =
        (!s.annexLength.isSome || (annex.eval a == 0x50#8)) := by
      cases hh : s.annexLength with
      | none => simp [BVExpr.eval_const]
      | some n => exact same_eq annex 0x50 a
    rw [aBit]
    change (if ((_ && (_ && (_ && _))) && decide ((cost.eval a).toNat ≤ ((wide ticks).eval a).toNat)) then _ else _) = _
    rw [total,wide_eq]
    simp only [BVExpr.eval_const,BitVec.toNat_ofNat, Nat.mod_eq_of_lt lim]
    have hc : (UInt8.ofBitVec (control.eval a) == 0xdb) = (control.eval a == 0xdb#8) := by bv_normalize
    have ha : (UInt8.ofBitVec (annex.eval a) == 0x50) = (annex.eval a == 0x50#8) := by bv_normalize
    simp only [expected,ok,Bool.true_and,hc,ha,Bool.and_assoc]
    let good := (control.eval a == 0xdb#8) && ((!s.annexLength.isSome || (annex.eval a == 0x50#8)) &&
      (decide (dn ≤ limit s) && (decide (tn ≤ 16000000) && decide ((dn+7)/8+dir ≤ tn))))
    change (if good then _ else _) = (if good then _ else _)
    split <;> rename_i h
    · have funded : (dn+7)/8+dir ≤ tn := by simp [good] at h; exact h.2.2.2.2
      change 1#1 ++ (spent.eval a ++ (diff ticks spent).eval a) =
        1#1 ++ (BitVec.ofNat 32 ((dn+7)/8+dir) ++ BitVec.ofNat 32 (tn-((dn+7)/8+dir)))
      have diff_eq (x y : BVExpr 32) : (diff x y).eval a = x.eval a - y.eval a := by
        change x.eval a + (~~~y.eval a + 1) = _; rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; rfl
      rw [diff_eq,low]
      have rem : ticks.eval a - BitVec.ofNat 32 ((dn+7)/8+dir) = BitVec.ofNat 32 (tn-((dn+7)/8+dir)) := by
        apply BitVec.toNat_inj.mp
        have fits : (dn+7)/8+dir < 2^32 := by omega
        simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
        change (2^32 - ((dn+7)/8+dir) + tn) % 2^32 = (tn-((dn+7)/8+dir))%2^32
        omega
      rw [rem]
    · rfl
  · simp [result,expected,ok]

end RegScript.NanoBase.EntryProgram
