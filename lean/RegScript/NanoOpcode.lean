import RegScript.NanoCircuitWord
import RegScript.NanoValueNumber
import RegScript.NanoArithmetic
import RegScript.NanoBytes
import RegScript.ReleaseWords
import RegScript.CPolicyBytes

namespace RegScript.NanoBase.Opcode

private def xorByte (a b : UInt8) := (xor32 a.toUInt32 b.toUInt32).toUInt8
private def notByte (a : UInt8) := (nand32 a.toUInt32 a.toUInt32).toUInt8
private def andByte (a b : UInt8) := notByte (nand32 a.toUInt32 b.toUInt32).toUInt8
private def orByte (a b : UInt8) := (nand32 (notByte a).toUInt32 (notByte b).toUInt32).toUInt8

def byteOutput (k : VM.CPolicyBytes.Kind) (a b : Bytes) : Bytes :=
  match k with
  | .xor => VM.paddedZip xorByte a b
  | .and => VM.paddedZip andByte a b
  | .or => VM.paddedZip orByte a b
  | .invert => a.map notByte
  | .reverse => a.reverse

theorem byteOutput_eq : byteOutput = VM.CPolicyBytes.Kind.output := by
  funext k a b
  cases k <;> simp only [byteOutput, VM.CPolicyBytes.Kind.output]
  all_goals congr 1 <;> funext x <;> try funext y
  all_goals simp only [xorByte, xor32_eq, andByte, orByte, notByte, nand32] <;> bv_decide

def truth (v : Bytes) : Bool :=
  let zero := fun b => byteEq b 0
  !(v.all zero || match v.reverse with
    | last :: tail => byteEq last 128 && tail.all zero
    | [] => false)

theorem truth_eq : truth = scriptTruthy := by
  funext v
  simp only [truth, byteEq_eq, scriptTruthy]
  cases v.reverse with
  | nil => rfl
  | cons x xs =>
    by_cases h : x = 128
    · subst x; rfl
    · simp [h, beq_eq_false_iff_ne.mpr h]

open Std.Tactic.BVDecide

private def signedLess : BVLogicalExpr :=
  let bias : BVExpr 64 := .const 0x8000000000000000
  .literal (.bin (.bin (.var 0) .xor bias) .ult (.bin (.var 1) .xor bias))

private def operands (x y : UInt64) : BVExpr.Assignment :=
  .branch 1 (.leaf ⟨x.toBitVec⟩) (.leaf ⟨y.toBitVec⟩)

private def signedLt (x y : UInt64) := Circuit.predicate signedLess (operands x y)

private theorem signedLt_eq (x y : UInt64) : signedLt x y = decide (x.toInt64 < y.toInt64) := by
  unfold signedLt
  rw [Circuit.predicate_eq]
  change ((x.toBitVec ^^^ 0x8000000000000000).ult (y.toBitVec ^^^ 0x8000000000000000)) = _
  bv_decide

private def equal : BVLogicalExpr := .literal (.bin (BVExpr.var (w := 64) 0) .eq (.var 1))
private def eqWord (x y : UInt64) := Circuit.predicate equal (operands x y)
private theorem eqWord_eq (x y : UInt64) : eqWord x y = (x == y) := by
  rw [eqWord, Circuit.predicate_eq]
  change (x.toBitVec == y.toBitVec) = _
  bv_decide

private def diff : BVExpr 64 := .bin (.var 0) .add (.bin (.un .not (.var 1)) .add (.const 1))
private def subWord (x y : UInt64) := UInt64.ofBitVec ((Circuit.wordProgram diff).compute (operands x y))
private theorem subWord_eq (x y : UInt64) : subWord x y = x - y := by
  rw [subWord, Circuit.compute_eq]
  change UInt64.ofBitVec (x.toBitVec + (~~~y.toBitVec + 1)) = x - y
  bv_decide

private def padded (extra idx : Nat) : BVExpr (extra+64) :=
  .append (.const (0 : BitVec extra)) (.var (w := 64) idx) rfl

private def sum : BVExpr 65 := .bin (padded 1 0) .add (padded 1 1)
private def product : BVExpr 128 := .bin (padded 64 0) .mul (padded 64 1)
private def sumWord (x y : UInt64) := ((Circuit.wordProgram sum).compute (operands x y)).toNat
private def mulWord (x y : UInt64) := ((Circuit.wordProgram product).compute (operands x y)).toNat

private theorem sumWord_eq (x y : UInt64) : sumWord x y = x.toNat + y.toNat := by
  rw [sumWord, Circuit.compute_eq]
  change (((0#1 ++ x.toBitVec) + (0#1 ++ y.toBitVec)) : BitVec 65).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_append (0#1) x.toBitVec, BitVec.toNat_append (0#1) y.toBitVec]
  simp only [BitVec.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or, UInt64.toNat_toBitVec]
  have := x.toNat_lt
  have := y.toNat_lt
  omega

private theorem mulWord_eq (x y : UInt64) : mulWord x y = x.toNat * y.toNat := by
  rw [mulWord, Circuit.compute_eq]
  change (((0#64 ++ x.toBitVec) * (0#64 ++ y.toBitVec)) : BitVec 128).toNat = _
  rw [BitVec.toNat_mul, BitVec.toNat_append (0#64) x.toBitVec, BitVec.toNat_append (0#64) y.toBitVec]
  simp only [BitVec.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or, UInt64.toNat_toBitVec]
  exact Nat.mod_eq_of_lt (by
    have h := Nat.mul_lt_mul_of_lt_of_le x.toNat_lt (Nat.le_of_lt y.toNat_lt) (by decide)
    simpa using h)

open ReleaseWords in
private def readNumber (e : Effects σ) : Step σ UInt64 := do
  let selector ← e.codeByte
  let value ← e.source selector
  liftM (ValueNumber.numeric selector value)

private theorem readNumber_eq : @readNumber σ = @ReleaseWords.readNumber σ := by
  funext e
  simp only [readNumber,ReleaseWords.readNumber,ValueNumber.numeric_eq]

open ReleaseWords in
def arithmetic (e : Effects σ) (op : UInt8) (dst : Nat) : Step σ Unit := do
  let high ← if op = 0x20 then do
    let high ← e.codeByte
    guard (high < 16)
    e.debit 1
    pure high.toNat
  else pure 0
  let x ← readNumber e
  let y ← readNumber e
  match op with
  | 4 => e.write dst (word (sumWord x y))
  | 5 => e.write dst (word (subWord x y).toNat)
  | 6 => e.write dst (VM.boolValue (eqWord x y))
  | 7 => e.write dst (VM.boolValue (signedLt x y))
  | 0x20 =>
    let product := mulWord x y
    e.write high (word (product / 2^64))
    e.write dst (word product)
  | _ => failure

theorem arithmetic_eq : @arithmetic σ = @ReleaseWords.arithmetic σ := by
  funext e op dst
  simp only [arithmetic, ReleaseWords.arithmetic, readNumber_eq, eqWord_eq, sumWord_eq, mulWord_eq,
    subWord_eq, signedLt_eq]
  by_cases h4 : op = 4 <;> by_cases h5 : op = 5 <;> by_cases h6 : op = 6 <;>
    by_cases h7 : op = 7 <;> by_cases h32 : op = 32 <;> simp_all

end RegScript.NanoBase.Opcode
