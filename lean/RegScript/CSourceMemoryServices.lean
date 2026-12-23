import RegScript.CSourceMemoryLayout
import RegScript.ReleaseMachine

namespace RegScript.CSource.MemoryServices
open VM ReleaseMachine ReleaseWords

inductive Selector where
  | reg (r : Register)
  | bytes (bs : Bytes)
  | ordinal
  | bank (id mode : Nat)
  | invalid
  deriving DecidableEq

/-- Decode the C constant span and the shift/mask bank addressing formula
before executing a stateful access. -/
def decode (sel : UInt8) (inLoop : Bool) : Selector :=
  let i := sel.toNat
  match sourceCode.route (cEnumValue! "RS_REGISTERS") sel inLoop with
  | .reg r => .reg r
  | .array data off n => .bytes ((data.drop off).take n)
  | .ordinal => .ordinal
  | .bank =>
    let (id, mode) := bankSelector.address i
    .bank id mode
  | .invalid => .invalid

def key (sel : UInt8) (inLoop : Bool) : Selector :=
  let i := sel.toNat
  if h : i < 15 then .reg ⟨i,h⟩
  else if 16 ≤ i ∧ i < 32 then .bytes [(i-16).toUInt8]
  else if 32 ≤ i ∧ i < 48 then .bytes (List.replicate (RestrictedC.zeroLength i) 0)
  else if i = 48 ∧ inLoop then .ordinal
  else if 64 ≤ i ∧ i < 128 then .bank ((i-64)/8) (i%8) else .invalid

theorem decode_eq (sel : UInt8) (inLoop : Bool) : decode sel inLoop = key sel inLoop := by
  have all : ∀ i : Fin 256, ∀ loop, decode i.val.toUInt8 loop = key i.val.toUInt8 loop := by
    decide +kernel
  simpa using all ⟨sel.toNat,sel.toNat_lt⟩ inLoop

theorem read_eval [Monad m] {α : Type} (length : α → Nat) (peek : m α) (debit : Nat → m Unit) :
    readCode.eval length peek debit = (do
      let v ← peek
      debit (units (length v))
      return v) := by
  have round (n : Nat) : (n + 8 - 1) / 8 = (n + 7) / 8 := by omega
  simp only [read_code, RestrictedC.dequeReadProgram, RestrictedC.BankRead.eval,
    RestrictedC.units_eval, units, round]

def read (id age : Nat) : Op Bytes :=
  readCode.eval List.length (peek id age) debit

theorem read_eq (id age : Nat) : read id age = readBank id age :=
  read_eval List.length (peek id age) debit

def source (ord : Option Nat) (sel : UInt8) : Op Bytes := do
  match decode sel ord.isSome with
  | .reg r => return (← get).registers r
  | .bytes v => return v
  | .ordinal => return [(← liftM ord).toUInt8]
  | .invalid => failure
  | .bank id mode =>
    bankSelector.lookup mode (liftM ord) (bankCount id) (peek id)

theorem source_eq (ord : Option Nat) (sel : UInt8) :
    source ord sel = ReleaseMachine.source ord sel := by
  let i := sel.toNat
  by_cases reg : i < 15
  · simp [source, decode_eq, key, ReleaseMachine.source, show sel.toNat = i from rfl, reg]
  by_cases small : 16 ≤ i ∧ i < 32
  · simp [source, decode_eq, key, ReleaseMachine.source, show sel.toNat = i from rfl, reg, small]
  by_cases zero : 32 ≤ i ∧ i < 48
  · simp [source, decode_eq, key, ReleaseMachine.source, show sel.toNat = i from rfl, reg, small, zero]
  by_cases ordinal : i = 48
  · cases ord <;> simp [source, decode_eq, key, ReleaseMachine.source, show sel.toNat = i from rfl, ordinal] <;> rfl
  by_cases valid : 64 ≤ i ∧ i < 128 <;>
    simp [source, decode_eq, key, ReleaseMachine.source, show sel.toNat = i from rfl,
      reg, small, zero, ordinal, valid, selector_code, RestrictedC.selectorProgram, RestrictedC.BankSelector.lookup,
      bankCount, guard, failure] <;> rfl

def operand (e : Effects σ) : Step σ Bytes :=
  operandCode.eval e.codeByte e.source

theorem operand_eq (e : Effects σ) : operand e = ReleaseWords.operand e := by
  rw [operand, operand_code]
  rfl

/-- Both the value and physical machines execute the same recovered
destination selection. The successful store branch supplies the bounds
needed to construct the register and its inline write. -/
def destination [Alternative m] {α : Type} (dst len : Nat)
    (push : Nat → Bool → m α) (store : dst < 15 → len ≤ 520 → m α) : m α :=
  writeCode.eval (cEnumValue! "RS_REGISTERS") (cEnumValue! "RS_VALUE_BYTES") dst len push store

/-- rs_write_value sends destination fifteen through push with both flags
false. In a declared frame the first branch of push always selects bank zero. -/
def write (dst : Nat) (bs : Bytes) : Op Unit :=
  destination dst bs.length (fun id overwrite => push id overwrite bs)
    (fun _ _ => modify fun st => {st with registers := fun r => if r.val = dst then bs else st.registers r})

theorem write_eq (dst : Nat) (bs : Bytes) : write dst bs = ReleaseMachine.write dst bs := by
  rw [write,destination,write_code]
  unfold RestrictedC.WriteProgram.eval RestrictedC.writeProgram
  by_cases last : dst = 15
  · simp [ReleaseMachine.write, last]
  by_cases good : dst < 15 ∧ bs.length ≤ 520
  · have ok : ¬(15 ≤ dst ∨ 520 < bs.length) := by omega
    simp [ReleaseMachine.write, last, good, ok, guard]
  · have bad : 15 ≤ dst ∨ 520 < bs.length := by omega
    simp [ReleaseMachine.write, last, good, bad, guard, failure]
    rfl

end RegScript.CSource.MemoryServices
