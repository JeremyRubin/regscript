import RegScript.Nano.Arithmetic
import RegScript.Nano.Encoding.Serialize
import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.Fields
open Arithmetic

/-- A big-endian byte is appended at the low end of the wider register. -/
def unsigned (bytes : Bytes) := bytes.foldl (fun n b => add (n <<< 8) b.toNat) 0

theorem unsigned_eq : unsigned = VM.unsigned := by
  funext bs
  simp only [unsigned, VM.unsigned, add_eq, Nat.shiftLeft_eq]

def bigEndian (n width : Nat) := (Auth.le width n).reverse

theorem bigEndian_eq : bigEndian = VM.bigEndian := by
  funext n width
  simp [bigEndian, Auth.le_eq, Host.le, VM.bigEndian, List.map_reverse]

/-- Shift and width select consecutive wires, counted from the most
significant end. Out-of-range offsets use saturating subtraction. -/
def field (n bits off width : Nat) := (n >>> sub bits (add off width)) % 2^width

theorem field_eq : field = VM.field := by funext n bits off w; simp [VM.field, field]

private def fixed (n w : Nat) : Option Bytes :=
  if lt 0 w && !lt 8 w && lt n (256^w) then some (bigEndian n w) else none

private theorem fixed_eq : fixed = CSource.ReleaseFieldOps.fixed := by
  funext n w
  simp [fixed, CSource.ReleaseFieldOps.fixed, bigEndian_eq]
  split <;> split <;> simp_all <;> omega

def slice (_ : Bool) (v : Bytes) (byteMode : Bool) (start len out : Nat) : Option Bytes := do
  let unit := if byteMode then 8 else 1
  let i := mul start unit
  let bits := mul len unit
  guard (lt 0 out && !lt (out <<< 3) bits && !lt (v.length <<< 3) (add i bits))
  return bigEndian (field (unsigned v) (v.length <<< 3) i bits) out

theorem slice_eq : slice = ReleaseMachine.sliceOut := by
  funext c v mode i n w
  cases c <;> try rw [ReleaseMachine.sliceOut_eq]
  all_goals
    simp only [slice, ReleaseMachine.sliceOut, Arithmetic.mul_eq, add_eq, lt_eq, unsigned_eq,
      bigEndian_eq, field_eq, Nat.shiftLeft_eq, Nat.reducePow, Nat.mul_comm _ 8, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, Bool.false_eq_true,
      ↓reduceIte, and_assoc]

def digits (_ : Bool) (v : Bytes) (off : Nat) (width : UInt8) (count : Nat) : Option Bytes := do
  let w := width.toNat
  guard (1 ≤ w ∧ w ≤ 8 ∧ 1 ≤ count ∧ count ≤ 64 ∧ add off (mul w count) ≤ v.length <<< 3)
  return (List.range count).map fun i =>
    (field (unsigned v) (v.length <<< 3) (add off (mul i w)) w).toUInt8

theorem digits_eq : digits = ReleaseMachine.digitsOut := by
  funext c v off w count
  cases c <;> try rw [ReleaseMachine.digitsOut_eq]
  all_goals simp [digits, ReleaseMachine.digitsOut, unsigned_eq, field_eq, Nat.shiftLeft_eq, Nat.mul_comm _ 8]

def join (_ : Bool) (a b : Bytes) (shift width : UInt8) : Option Bytes := do
  guard (a.length ≤ 8 ∧ b.length ≤ 8)
  guard (shift.toNat ≤ 64 ∧ lt (unsigned b) (2^shift.toNat))
  fixed (add (unsigned a <<< shift.toNat) (unsigned b)) width.toNat

theorem join_eq : join = ReleaseMachine.joinOut := by
  funext c a b s w
  cases c <;> try rw [ReleaseMachine.joinOut_eq]
  all_goals simp [join, ReleaseMachine.joinOut, CSource.ReleaseFieldOps.joinedSpec, unsigned_eq,
    fixed_eq, Nat.shiftLeft_eq]

def reduction (rhs flags : UInt8) (left right : Bytes) : Option Bytes := do
  let mode ← ReleaseReduction.decode (flags.toNat / 8 % 16)
  let other := if flags.toNat < 128 then List.replicate left.length rhs else right
  let n ← ReleaseReduction.reduce mode left other
  (fixed n (flags.toNat % 8 + 1)).map List.reverse

theorem reduction_eq : reduction = ReleaseReduction.output := by
  unfold reduction ReleaseReduction.output
  rw [fixed_eq]

end RegScript.NanoBase.Fields
