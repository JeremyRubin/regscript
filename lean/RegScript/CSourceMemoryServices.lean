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
def decode (sel : UInt8) : Selector :=
  let i := sel.toNat
  let f := layout.val
  if h : i < cEnumValue! "RS_REGISTERS" then .reg ⟨i,h⟩
  else if f.smallLo ≤ i ∧ i ≤ f.smallHi then .bytes (((f.small.map Nat.toUInt8).drop (i-f.smallLo)).take 1)
  else if f.zeroLo ≤ i ∧ i ≤ f.zeroHi then .bytes ((List.replicate 15 0).take (i-f.zeroLo))
  else if i = f.ordinal then .ordinal
  else if f.bankLo ≤ i ∧ i ≤ f.bankHi then .bank ((i-f.bankLo) >>> f.bankShift) (i &&& f.modeMask)
  else .invalid

def key (sel : UInt8) : Selector :=
  let i := sel.toNat
  if h : i < 15 then .reg ⟨i,h⟩
  else if 16 ≤ i ∧ i < 32 then .bytes [(i-16).toUInt8]
  else if 32 ≤ i ∧ i < 48 then .bytes (List.replicate (i-32) 0)
  else if i = 48 then .ordinal
  else if 64 ≤ i ∧ i < 128 then .bank ((i-64)/8) (i%8) else .invalid

theorem decode_eq (sel : UInt8) : decode sel = key sel := by
  have all : ∀ i : Fin 256, decode i.val.toUInt8 = key i.val.toUInt8 := by decide +kernel
  simpa using all ⟨sel.toNat,sel.toNat_lt⟩

def read (id age : Nat) : Op Bytes := do
  let v ← peek id age
  debit ((v.length + (layout.val.unit-1)) / layout.val.unit)
  return v

theorem read_eq (id age : Nat) : read id age = readBank id age := rfl

def source (ord : Option Nat) (sel : UInt8) : Op Bytes := do
  match decode sel with
  | .reg r => return (← get).registers r
  | .bytes v => return v
  | .ordinal => return [(← liftM ord).toUInt8]
  | .invalid => failure
  | .bank id mode =>
    if mode ≤ layout.val.ageMax then read id mode
    else
      let i ← liftM ord
      let b ← bank id
      guard (i < b.values.length)
      read id (if mode = layout.val.newest then i else b.values.length-1-i)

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
  · simp [source, decode_eq, key, ReleaseMachine.source, show sel.toNat = i from rfl, ordinal]
  by_cases valid : 64 ≤ i ∧ i < 128 <;>
    simp [source, decode_eq, key, ReleaseMachine.source, show sel.toNat = i from rfl,
      reg, small, zero, ordinal, valid, layout, read_eq, guard, failure] <;> rfl

def operand (ord : Option Nat) : Op Bytes := do source ord (← codeByte)

theorem operand_eq (ord : Option Nat) : operand ord = ReleaseWords.operand (effects ord) := by
  simp [operand, ReleaseWords.operand, effects, source_eq]

/-- rs_write_value sends destination fifteen through push with both flags
false. In a declared frame the first branch of push always selects bank zero. -/
def write (dst : Nat) (bs : Bytes) : Op Unit := do
  if dst = cEnumValue! "RS_REGISTERS" then push 0 false bs else
    if dst ≥ cEnumValue! "RS_REGISTERS" ∨ bs.length > cEnumValue! "RS_VALUE_BYTES" then failure
    else modify fun st => {st with registers := fun r => if r.val = dst then bs else st.registers r}

theorem write_eq (dst : Nat) (bs : Bytes) : write dst bs = ReleaseMachine.write dst bs := by
  by_cases last : dst = 15
  · simp [write, ReleaseMachine.write, last]
  by_cases good : dst < 15 ∧ bs.length ≤ 520
  · have ok : ¬(15 ≤ dst ∨ 520 < bs.length) := by omega
    simp [write, ReleaseMachine.write, last, good, ok, guard]
  · have bad : 15 ≤ dst ∨ 520 < bs.length := by omega
    simp [write, ReleaseMachine.write, last, good, bad, guard, failure]
    rfl

end RegScript.CSource.MemoryServices
