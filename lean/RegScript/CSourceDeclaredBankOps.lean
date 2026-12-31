import RegScript.CSource.Bank.Program
import RegScript.CSource.Bank.Write
import RegScript.ReleaseBankOps
import RegScript.CSourceMemoryServices
import RegScript.CSource.Policy.WordBytes
import RegScript.SLHFields

namespace RegScript.CSource.DeclaredBankOps
open VM ReleaseMachine

open RestrictedC (bankOpProgram BankOpProgram)

/-- Addressing and age immediates are consumed by the framing cursor before
the evaluator runs. The short bank number occupies its low nibble. -/
def address (kind : Nat) (tail : Bytes) : Option (Nat × Bytes) :=
  program.address kind tail

theorem address_eq (kind : Nat) (tail : Bytes) : address kind tail =
    (if kind ≥ 160 then match tail with | [] => none | id::bs => some (id.toNat,bs)
     else some (kind%16,tail)) := by
  have mask : kind &&& 15 = kind%16 := Nat.and_two_pow_sub_one_eq_mod kind 4
  by_cases short : kind < 160 <;> cases tail <;> simp [address, program_eq, BankOpProgram.address, bankOpProgram, short, mask] <;> omega

private def magnitude (v : Bytes) : Option Nat := do
  guard (v.length = program.width)
  return (WordBytes.read v true).toNat

private theorem magnitude_eq (v : Bytes) : magnitude v = (do
    guard (v.length = 8)
    return unsigned v.reverse) := by
  by_cases len : v.length = 8
  · have fits := unsigned_lt v.reverse
    rw [List.length_reverse, len] at fits
    simp [magnitude, program_eq, bankOpProgram, len, WordBytes.read_eq, UInt64.toNat_ofNat_of_lt' fits, guard]
  · simp [magnitude, program_eq, bankOpProgram, len, guard, failure]

def age (ord : Option Nat) (operand : UInt8) (extended : Nat) : Op Nat := do
  program.age (cEnumValue! "RS_REGISTERS") (liftM ord)
    (fun reg => do liftM (magnitude (← MemoryServices.source ord reg))) operand.toNat extended

private theorem liftedMagnitude (v : Bytes) :
    (liftM (magnitude v) : Op Nat) = (do guard (v.length = 8); return unsigned v.reverse) := by
  rw [magnitude_eq]
  by_cases ok : v.length = 8 <;> simp [guard, ok, failure] <;> rfl

theorem age_eq (ord : Option Nat) (operand : UInt8) (extra : Nat) :
    age ord operand extra = bankAge ord operand extra := by
  unfold age
  rw [program_eq]
  unfold BankOpProgram.age bankAge
  let n := operand.toNat
  by_cases small : n < 64
  · simp [bankOpProgram, show operand.toNat = n from rfl, small]
  by_cases packed : 240 ≤ n ∧ n ≤ 247
  · simp [bankOpProgram, show operand.toNat = n from rfl, small, packed]
  by_cases escaped : n = 255
  · simp [bankOpProgram, show operand.toNat = n from rfl, escaped]
  by_cases reg : 192 ≤ n ∧ n < 207
  · simp [bankOpProgram, show operand.toNat = n from rfl, small, packed, escaped, reg, MemoryServices.source_eq,
      liftedMagnitude]
  simp only [bankOpProgram, show operand.toNat = n from rfl, small, packed, escaped, reg, ↓reduceIte]
  congr 1
  funext i
  by_cases lo : n-128 < i
  · have hi : ¬i ≤ n-128 := by omega
    simp [lo, hi, guard, failure]; rfl
  · have hi : i ≤ n-128 := by omega
    simp [lo, hi, guard]

private theorem countWord_eq (n : UInt32) : bankOpProgram.countWord n = ReleaseWords.word n.toNat := by
  have bound := n.toNat_lt
  have shift (s : Nat) (h : 32 ≤ s) : n.toNat >>> s = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) h)
  simp [BankOpProgram.countWord, bankOpProgram, ReleaseWords.word, bigEndian, List.range_succ, shift]

def resolve (ord : Option Nat) : ReleaseControl.BankAge → Op Nat
  | .indexed operand ext => age ord operand ext
  | .cursor selector n => moveCursor selector n

theorem resolve_eq (ord : Option Nat) : resolve ord = resolveAge ord := by
  funext arg
  cases arg with
  | indexed operand ext => exact age_eq ord operand ext
  | cursor => rfl

/-- Framing consumed the optional bank ID and age fields. This switch
starts at the C bank-count guard and uses the shared cursor service. -/
def bankOp (ord : Option Nat) (dst kind id : Nat) (arg : Option ReleaseControl.BankAge) : Op Unit := do
  guard (dst < 15)
  let front := kind == 0xa2 && (id &&& 64) != 0
  let id := if front then id &&& 0xbf else id
  let n ← bankCount id
  let tag := program.tags[if front then 7 else program.opcode kind]?
  match tag with
  | some .read =>
    let a ← resolve ord (← liftM arg)
    MemoryServices.write dst (← MemoryServices.read id a)
  | some .write | some .push =>
    let v ← MemoryServices.source ord dst.toUInt8
    debit (RestrictedC.unitsProgram.eval v.length program.unit)
    push id (tag = some .write) v
  | some .pop | some .popFront =>
    let v ← pop id (tag = some .popFront)
    debit (RestrictedC.unitsProgram.eval v.length program.unit)
    MemoryServices.write dst v
  | some .count => MemoryServices.write dst (program.countWord n.toUInt32)
  | some .bwrite =>
    let a ← resolve ord (← liftM arg)
    guard (a < n)
    let v ← MemoryServices.source ord dst.toUInt8
    debit (RestrictedC.unitsProgram.eval v.length program.unit)
    ReleaseMachine.replace id a v
  | some .pushFront =>
    let v ← MemoryServices.source ord dst.toUInt8
    debit (RestrictedC.unitsProgram.eval v.length program.unit)
    pushFront id v
  | none => failure

theorem bankOp_eq (ord : Option Nat) (dst kind id : Nat) (arg : Option ReleaseControl.BankAge) :
    bankOp ord dst kind id arg = ReleaseMachine.bankOp ord dst kind id arg := by
  have opcode : bankOpProgram.opcode kind =
      (if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0) := by
    simp [BankOpProgram.opcode, bankOpProgram, Nat.shiftRight_eq_div_pow]
  have cost (n : Nat) : RestrictedC.unitsProgram.eval n bankOpProgram.unit = units n := rfl
  simp only [bankOp, ReleaseMachine.bankOp, program_eq, opcode, countWord_eq, resolve_eq, cost,
    MemoryServices.read_eq, MemoryServices.source_eq, MemoryServices.write_eq]
  generalize (if kind == 0xa2 && (id &&& 64) != 0 then 7 else
    if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0) = op
  generalize (if kind == 0xa2 && (id &&& 64) != 0 then id &&& 0xbf else id) = bankId
  iterate 6 (cases op <;> first | rfl | rename_i op)
  cases op
  · exact write_guard ord dst bankId arg
  · rename_i rest
    cases rest <;> rfl

theorem count_is_exact (len : Nat) (bounded : len ≤ 520000) : len.toUInt32.toNat = len :=
  UInt32.toNat_ofNat_of_lt' (by change len < 4294967296; omega)

end RegScript.CSource.DeclaredBankOps
