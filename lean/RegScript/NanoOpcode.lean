import RegScript.NanoCircuit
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

private def signedLt (x y : UInt64) :=
  Circuit.predicate signedLess (.branch 1 (.leaf ⟨x.toBitVec⟩) (.leaf ⟨y.toBitVec⟩))

private theorem signedLt_eq (x y : UInt64) : signedLt x y = decide (x.toInt64 < y.toInt64) := by
  unfold signedLt
  rw [Circuit.predicate_eq]
  change ((x.toBitVec ^^^ 0x8000000000000000).ult (y.toBitVec ^^^ 0x8000000000000000)) = _
  bv_decide

private def subWord (x y : UInt64) :=
  (Arithmetic.sub (Arithmetic.add x.toNat (2^64)) y.toNat).toUInt64

private theorem subWord_eq (x y : UInt64) : subWord x y = x-y := by
  apply UInt64.toNat_inj.mp
  simp [subWord, UInt64.toNat_sub]
  have := y.toNat_lt
  congr 1; omega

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
  | 4 => e.write dst (word (Arithmetic.add x.toNat y.toNat))
  | 5 => e.write dst (word (subWord x y).toNat)
  | 6 => e.write dst (VM.boolValue (!(Arithmetic.lt x.toNat y.toNat || Arithmetic.lt y.toNat x.toNat)))
  | 7 => e.write dst (VM.boolValue (signedLt x y))
  | 0x20 =>
    let product := Arithmetic.mul x.toNat y.toNat
    e.write high (word (product / 2^64))
    e.write dst (word product)
  | _ => failure

theorem arithmetic_eq : @arithmetic σ = @ReleaseWords.arithmetic σ := by
  have eq (x y : UInt64) : (!(Arithmetic.lt x.toNat y.toNat || Arithmetic.lt y.toNat x.toNat)) =
      (x == y) := by
    by_cases h : x = y
    · subst y; simp
    · have ne : x.toNat ≠ y.toNat := fun same => h (UInt64.toNat_inj.mp same)
      rcases Nat.lt_or_gt_of_ne ne with lt|lt <;> simp [lt, beq_eq_false_iff_ne.mpr h]
  funext e op dst
  simp only [arithmetic, ReleaseWords.arithmetic, eq, Arithmetic.add_eq, Arithmetic.mul_eq,
    subWord_eq, signedLt_eq]
  by_cases h4 : op = 4 <;> by_cases h5 : op = 5 <;> by_cases h6 : op = 6 <;>
    by_cases h7 : op = 7 <;> by_cases h32 : op = 32 <;> simp_all

end RegScript.NanoBase.Opcode
