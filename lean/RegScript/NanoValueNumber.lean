import RegScript.NanoValueProgram
import RegScript.NanoField
import RegScript.ReleaseWords

namespace RegScript.NanoBase.ValueNumber
open Std.Tactic.BVDecide CompiledMerkle ShaMessage ValueProgram

private def digit (prior : BVExpr 64) (v : ByteExpr) : BVExpr 64 :=
  .bin (.bin prior .mul (.const 256)) .add (.extract 0 64 v)

private theorem digit_eq (prior : BVExpr 64) (x : ByteExpr) (a : BVExpr.Assignment) (n : Nat)
    (h : prior.eval a = BitVec.ofNat 64 n) :
    (digit prior x).eval a = BitVec.ofNat 64 (n*256+(byte a x).toNat) := by
  simp only [digit,BVExpr.eval_bin,BVExpr.eval_const,BVBinOp.eval_mul,BVBinOp.eval_add,
    BVExpr.eval_extract,h,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

private def contains (v : Row) (i : Nat) : Bit :=
  if i < 1024 then .extract 10 1 (.bin (.append (.const 0#1) (length v) rfl : BVExpr 11)
    .add (.const (BitVec.ofNat 11 (1023-i)))) else .const 0

private theorem contains_eq (v : Row) (i : Nat) (a : BVExpr.Assignment) :
    flag a (contains v i) = decide (i < (read (v.eval a)).length) := by
  rw [length_read]
  have size := ((length v).eval a).isLt
  by_cases fits : i < 1024
  · simp only [contains,fits,if_true,flag,BVExpr.eval_extract,BVExpr.eval_bin,BVBinOp.eval_add,BVExpr.eval_const]
    change (((0#1 ++ (length v).eval a)+BitVec.ofNat 11 (1023-i)).extractLsb' 10 1).getLsbD 0 = _
    rw [BitVec.getLsbD_extractLsb']
    change ((0#1 ++ (length v).eval a) + BitVec.ofNat 11 (1023-i)).getLsbD 10 = _
    rw [BitVec.getLsbD_succ_last]
    change decide (1024 ≤ ((0#1 ++ (length v).eval a).toNat+(1023-i)%2048)%2048) = _
    rw [BitVec.toNat_append]
    simp only [BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · simp [flag,contains,fits,show ¬ i < ((length v).eval a).toNat by omega]

/-- Outside the live span the multiplier is one and the digit is zero.
The prior word enters each stage exactly once, regardless of length. -/
private def readPrefix (v : Row) : Nat → BVExpr 64
  | 0 => .const 0
  | i+1 =>
    let take := contains v i
    let factor : BVExpr 64 := HeaderFacts.select take (.const 256) (.const 1)
    let x := HeaderFacts.select take (atByte v i) (.const 0)
    .bin (.bin (readPrefix v i) .mul factor) .add (.extract 0 64 x)

private theorem prefix_eq (v : Row) (a : BVExpr.Assignment) (i : Nat) :
    ((readPrefix v i).eval a) = BitVec.ofNat 64 (VM.unsigned ((read (v.eval a)).take i)) := by
  induction i with
  | zero => simp [readPrefix,VM.unsigned]
  | succ i ih =>
    simp only [readPrefix,BVExpr.eval_bin,BVBinOp.eval_add,BVBinOp.eval_mul,BVExpr.eval_extract,HeaderFacts.select_eq,
      contains_eq,BVExpr.eval_const,decide_eq_true_eq]
    by_cases take : i < (read (v.eval a)).length
    · rw [if_pos take,if_pos take,List.take_succ_eq_append_getElem take,read_at _ _ _ take]
      change (digit (readPrefix v i) (atByte v i)).eval a =
        BitVec.ofNat 64 (VM.unsigned (((read (v.eval a)).take i) ++ [byte a (atByte v i)]))
      exact (digit_eq _ _ a _ ih).trans (by simp [VM.unsigned,List.foldl_append])
    · rw [if_neg take,if_neg take,ih,List.take_of_length_le (Nat.le_of_not_lt take),
        List.take_of_length_le (Nat.le_succ_of_le (Nat.le_of_not_lt take))]
      simp

private def xorZero (x : BVExpr w) : Bit := .un .not (Field.nonzero x)
private theorem zero_eq (x : BVExpr w) (a : BVExpr.Assignment) :
    flag a (xorZero x) = decide ((x.eval a).toNat = 0) := by
  simp only [xorZero,flag,BVExpr.eval_un,BVUnOp.eval_not,BitVec.getLsbD_not]
  change (!(((Field.nonzero x).eval a).getLsbD 0)) = _
  rw [Field.nonzero_eq]; by_cases h : (x.eval a).toNat = 0 <;> simp [Field.nat,h]

private def fromRegister (sel : ByteExpr) : Bit := band (same (.bin sel .and (.const 240)) (.const 0))
  (.un .not (same sel (.const 15)))

private def fromBank (sel : ByteExpr) : Bit := same (.bin sel .and (.const 192)) (.const 64)
private def zeros (sel : ByteExpr) : Bit := same (.bin sel .and (.const 240)) (.const 32)

private theorem selectors (sel : ByteExpr) (a : BVExpr.Assignment) :
    let i := (byte a sel).toNat
    flag a (fromRegister sel) = decide (i < 15) ∧
    flag a (fromBank sel) = decide (64 ≤ i ∧ i < 128) ∧
    flag a (zeros sel) = decide (32 ≤ i ∧ i < 48) := by
  have finite : ∀ i : Fin 256, let x := UInt8.ofFin i
    (((x &&& 240) == 0) && !(x == 15)) = decide (i.val < 15) ∧
    ((x &&& 192) == 64) = decide (64 ≤ i.val ∧ i.val < 128) ∧
    ((x &&& 240) == 32) = decide (32 ≤ i.val ∧ i.val < 48) := by decide +kernel
  have neg (x : Bit) : flag a (.un .not x) = !flag a x := by simp [flag]
  simp only [fromRegister,fromBank,zeros,band_eq,same_eq,neg]
  exact finite (byte a sel).toFin

/-- Low 64 bits carry a number and pin 64 indicates a valid operand.
Selectors and lengths are both wire values. -/
def result (capacity : Nat) (sel : ByteExpr) (v : Row) : BVExpr 65 :=
  let typed : Bit := .bin (fromRegister sel) .or (fromBank sel)
  let eight := xorZero (.bin (length v) .xor (.const 8))
  let ok : Bit := .bin (.un .not typed) .or eight
  .append ok (HeaderFacts.select (zeros sel) (.const 0) (readPrefix v capacity)) rfl

def decode (v : BitVec 65) : Option UInt64 :=
  if v.getLsbD 64 then some ⟨v.extractLsb' 0 64⟩ else none

/-- Only a successful, nonzero-selector operand needs its payload
digits. Typed rows with other lengths reject before the value is used. -/
def Sufficient (capacity : Nat) (sel : UInt8) (xs : Bytes) : Prop :=
  ((sel.toNat<15 ∨ 64≤sel.toNat ∧ sel.toNat<128) → xs.length=8) →
  ¬(32≤sel.toNat ∧ sel.toNat<48) → xs.length≤capacity

theorem result_eq (capacity : Nat) (sel : ByteExpr) (v : Row) (a : BVExpr.Assignment)
    (fit : Sufficient capacity (byte a sel) (read (v.eval a))) :
    decode ((result capacity sel v).eval a) = ReleaseWords.numeric (byte a sel) (read (v.eval a)) := by
  have flags := selectors sel a
  have eight : flag a (xorZero (.bin (length v) .xor (.const 8))) = decide ((read (v.eval a)).length = 8) := by
    rw [zero_eq,length_read]
    change decide ((((length v).eval a) ^^^ 8#10).toNat = 0) = decide (((length v).eval a).toNat = 8)
    have k (x : BitVec 10) : (x ^^^ 8#10 = 0) ↔ x = 8#10 := by bv_decide
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (show (x : BitVec 10) → (x ^^^ 8#10).toNat = (0#10).toNat ↔ x.toNat = (8#10).toNat from
      fun x => BitVec.toNat_inj.trans ((k x).trans BitVec.toNat_inj.symm)) _
  have lo (h : BitVec 1) (n : BitVec 64) : (h ++ n).getLsbD 64 = h.getLsbD 0 := by bv_decide
  have combine (x y : Bit) : flag a (.bin x .or y) = (flag a x || flag a y) := by simp [flag]
  have neg (x : Bit) : flag a (.un .not x) = !flag a x := by simp [flag]
  simp only [decode,result,BVExpr.eval_append,lo,BitVec.extractLsb'_append_eq_right,
    HeaderFacts.select_eq,flags.2.2,prefix_eq,
    BVExpr.eval_const]
  change (if flag a _ then _ else _) = _
  rw [combine,neg,combine,eight,flags.1,flags.2.1]
  rw [← Bool.decide_or]
  by_cases typed : (byte a sel).toNat < 15 ∨ 64 ≤ (byte a sel).toNat ∧ (byte a sel).toNat < 128 <;>
    by_cases size : (read (v.eval a)).length = 8 <;>
    by_cases z : 32 ≤ (byte a sel).toNat ∧ (byte a sel).toNat < 48 <;>
    simp only [ReleaseWords.numeric,typed,size,z,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.true_or,Bool.false_or,Bool.false_eq_true,if_true,if_false,guard,bind,pure,failure] <;>
    first | rfl | (rw [List.take_of_length_le (fit (by simp_all) (by assumption))]; rfl)

/-- Execute the scalar operand reader with the live selector and value
row in separate input regions. Only the maximum extent selects code. -/
def evaluate (capacity : Nat) (selector : UInt8) (value : BitVec Width) :=
  let args : BVExpr.Assignment := .branch 1 (.leaf ⟨selector.toBitVec⟩) (.leaf ⟨value⟩)
  decode ((Circuit.wordProgram (result capacity (.var 0) (.var 1))).compute args)

theorem evaluate_eq (capacity : Nat) (selector : UInt8) (value : BitVec Width)
    (fit : (read value).length ≤ capacity) :
    evaluate capacity selector value = ReleaseWords.numeric selector (read value) := by
  let a : BVExpr.Assignment := .branch 1 (.leaf ⟨selector.toBitVec⟩) (.leaf ⟨value⟩)
  simp only [evaluate,Circuit.compute_eq]
  exact result_eq capacity (.var 0) (.var 1) a (fun _ _ => fit)

def numeric (sel : UInt8) (bytes : Bytes) : Option UInt64 :=
  if bytes.length ≤ 520 then
    evaluate bytes.length sel (fromFrame (BankProgram.encodeValue 520 bytes))
  else ReleaseWords.numeric sel bytes

theorem numeric_eq : numeric = ReleaseWords.numeric := by
  funext sel bytes
  unfold numeric
  split <;> rename_i fit
  · rw [evaluate_eq,read_bank _ fit]
    rw [read_bank _ fit]
    exact Nat.le_refl _
  · rfl

private def packed (sel : UInt8) (bytes : Bytes) : Option UInt64 := do
  let i := sel.toNat
  if i < 15 ∨ 64 ≤ i ∧ i < 128 then guard (bytes.length = 8)
  return if 32 ≤ i ∧ i < 48 then 0 else (VM.unsigned bytes).toUInt64

@[csimp] private theorem numeric_packed : numeric = packed := numeric_eq

def operand (e : ReleaseWords.Effects σ) : ReleaseWords.Step σ UInt64 := do
  let sel ← e.codeByte
  liftM (numeric sel (← e.source sel))

theorem operand_eq : @operand σ = @ReleaseWords.readNumber σ := by
  funext e; simp only [operand,ReleaseWords.readNumber,numeric_eq]

end RegScript.NanoBase.ValueNumber
