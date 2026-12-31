import RegScript.Nano.Values.SignedDigits
import RegScript.Nano.Values.RowTruth

namespace RegScript.NanoBase.RowWord
open Std.Tactic.BVDecide CompiledMerkle ValueProgram ShaMessage VM

def zero (x : Word) : Bit := .un .not (Field.nonzero x)

theorem zero_eq (x : Word) (a : BVExpr.Assignment) : flag a (zero x) = decide ((x.eval a).toNat=0) := by
  simp only [zero,flag,BVExpr.eval_un,BVUnOp.eval_not,BitVec.getLsbD_not]
  change (!flag a (Field.nonzero x))=_
  rw [flag,Field.nonzero_eq];by_cases z : (x.eval a).toNat=0 <;> simp [Field.nat,z]

def negate (x : Word) : Word := .bin (.un .not x) .add (.const 1)

theorem negate_eq (x : Word) (a : BVExpr.Assignment) :
    (negate x).eval a = (0 - UInt64.ofBitVec (x.eval a)).toBitVec := by
  change ~~~(x.eval a)+1=0-(x.eval a)
  bv_normalize

def fold (xs : List ByteExpr) (acc : Word) : Word :=
  xs.foldl (fun v b => .bin (.bin v .mul (.const 256)) .add (.extract 0 64 b)) acc

theorem fold_eq (xs : List ByteExpr) (acc : Word) (a : BVExpr.Assignment) :
    (fold xs acc).eval a=((xs.map (byte a)).foldl CPolicyWord.appendDigit (UInt64.ofBitVec (acc.eval a))).toBitVec := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    rw [fold,List.foldl_cons,←fold,ih,List.map_cons,List.foldl_cons]
    have step : UInt64.ofBitVec ((BVExpr.bin (.bin acc .mul (.const 256)) .add (.extract 0 64 b)).eval a)=
        CPolicyWord.appendDigit (UInt64.ofBitVec (acc.eval a)) (byte a b) := by
      apply UInt64.toBitVec_inj.mp
      change (acc.eval a)*256+(b.eval a).extractLsb' 0 64 = (acc.eval a)*256+(b.eval a).zeroExtend 64
      congr 1
      apply BitVec.toNat_inj.mp
      simp [BitVec.zeroExtend]
    rw [step]

structure Decoded where
  accept : Bit
  value : Word

def Decoded.get (d : Decoded) (a : BVExpr.Assignment) : Option UInt64 :=
  if flag a d.accept then some (UInt64.ofBitVec (d.value.eval a)) else none

/-- Inspect the top digit and interpret the remaining digits as an unsigned
magnitude. The ninth digit may carry only the sign. -/
def decodeSigned (xs : List ByteExpr) : Decoded :=
  if xs.length≤9 then match xs.reverse with
    | [] => ⟨.const 1,.const 0⟩
    | top :: rest =>
      let digit : Word := .extract 0 64 (.extract 0 7 top)
      let mag := fold rest digit
      let negative : Bit := .extract 7 1 top
      let extent : Bit := if rest.length<8 then .const 1 else zero digit
      let fits := HeaderFacts.select negative (below mag (.const 0x8000000000000001)) (below mag (.const 0x8000000000000000))
      ⟨band extent fits,HeaderFacts.select negative (negate mag) mag⟩
  else ⟨.const 0,.const 0⟩

theorem decodeSigned_eq (xs : List ByteExpr) (a : BVExpr.Assignment) :
    (decodeSigned xs).get a=CPolicyWord.decodeBits (xs.map (byte a)) := by
  unfold decodeSigned CPolicyWord.decodeBits
  simp only [List.length_map,←List.map_reverse]
  by_cases len : xs.length≤9
  · simp only [len,if_true]
    cases h : xs.reverse with
    | nil => simp [Decoded.get,flag]
    | cons top rest =>
      let b := byte a top
      let digit : Word := .extract 0 64 (.extract 0 7 top)
      let negative : Bit := .extract 7 1 top
      let mag := fold rest digit
      let m := (rest.map (byte a)).foldl CPolicyWord.appendDigit ((b%128).toUInt64)
      have deq : UInt64.ofBitVec (digit.eval a)=(b%128).toUInt64 := by
        apply UInt64.toBitVec_inj.mp
        change ((top.eval a).extractLsb' 0 7).extractLsb' 0 64 = ((top.eval a)%128).zeroExtend 64
        apply BitVec.toNat_inj.mp
        simp [BitVec.zeroExtend]
      have meq : UInt64.ofBitVec (mag.eval a)=m := by
        apply UInt64.toBitVec_inj.mp
        rw [show mag.eval a=(fold rest digit).eval a from rfl,fold_eq,deq]
      have ne : flag a negative=decide (128≤b) := by
        change ((top.eval a).extractLsb' 7 1).getLsbD 0 = decide (128#8≤top.eval a)
        rw [BitVec.getLsbD_extractLsb', Nat.add_zero, show decide (0 < 1) = true by rfl, Bool.true_and]
        exact BitVec.getLsbD_last (top.eval a)
      have natural : (mag.eval a).toNat=m.toNat := congrArg UInt64.toNat meq
      have dz : (digit.eval a).toNat=0 ↔ b%128=0 := by
        have e := congrArg UInt64.toNat deq
        simp only [UInt8.toNat_toUInt64] at e
        change (digit.eval a).toNat=(b%128).toNat at e
        rw [e]; change _ = (0:UInt8).toNat ↔ _; exact UInt8.toNat_inj
      have ex : flag a (if rest.length<8 then (.const 1 : Bit) else zero digit) =
          decide (rest.length<8 ∨ b%128=0) := by
        by_cases r : rest.length<8
        · simp [r,flag]
        · simp [r,zero_eq,dz]
      have fits : flag a (HeaderFacts.select negative (below mag (.const 0x8000000000000001)) (below mag (.const 0x8000000000000000))) =
          CPolicyWord.fits (decide (128≤b)) m := by
        change (HeaderFacts.select _ _ _ |>.eval a).getLsbD 0=_
        rw [HeaderFacts.select_eq,ne,CPolicyWord.fits]
        split
        · rw [←flag,below_eq,natural]
          change decide (m.toNat<9223372036854775809)=decide (m.toNat≤9223372036854775808)
          by_cases z : m.toNat≤9223372036854775808 <;> simp [z,show (m.toNat<9223372036854775809) ↔ (m.toNat≤9223372036854775808) by omega]
        · exact (below_eq _ _ a).trans (by rw [natural];rfl)
      have out : UInt64.ofBitVec ((HeaderFacts.select negative (negate mag) mag).eval a)=CPolicyWord.finishWord (decide (128≤b)) m := by
        rw [HeaderFacts.select_eq,ne,CPolicyWord.finishWord];split
        · rw [negate_eq,←meq]
        · exact meq
      change (if flag a (band (if rest.length<8 then (.const 1) else zero digit) (HeaderFacts.select negative
          (below mag (.const 0x8000000000000001)) (below mag (.const 0x8000000000000000)))) then
          some (UInt64.ofBitVec ((HeaderFacts.select negative (negate mag) mag).eval a)) else none) =
        if (rest.map (byte a)).length<8 ∨ b%128=0 then
          if CPolicyWord.fits (decide (128≤b)) m then some (CPolicyWord.finishWord (decide (128≤b)) m) else none else none
      rw [band_eq,ex,fits,out,List.length_map]
      by_cases extent : rest.length<8 ∨ b%128=0 <;> simp [extent]
  · simp [len,Decoded.get,flag]

end RegScript.NanoBase.RowWord
