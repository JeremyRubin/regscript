import RegScript.ReleaseBankOps
import RegScript.CSourceMemoryServices
import RegScript.CSourceWordBytes
import RegScript.SLHFields

namespace RegScript.CSource.DeclaredBankOps
open VM ReleaseMachine

private structure Format where
  ordinal : Nat
  reverse : Nat
  reg : Nat
  double : Nat
  doubleEnd : Nat
  escaped : Nat
  extended : Nat
  shift : Nat
  mask : Nat
  width : Nat
  unit : Nat

private def deque_ageText (f : Format) : List String :=
  ["static _Bool deque_age(Machine *m, Reader *r, uint8_t operand, uint64_t *age) {",
   "    if (operand < " ++ toString f.ordinal ++ ") {",
   "        *age = operand;",
   "    } else if (operand == " ++ toString f.escaped ++ ") {",
   "        uint32_t extended;",
   "        if (!rs_uleb32(r, &extended))",
   "            return 0;",
   "        *age = extended;",
   "    } else if (operand >= " ++ toString f.reg ++ " && operand < " ++ toString f.reg ++ " + RS_REGISTERS) {",
   "        RsSpan word;",
   "        if (!read_cell(m, operand - " ++ toString f.reg ++ ", &word) || word.len != " ++ toString f.width ++ ")",
   "            return 0;",
   "        *age = 0;",
   "        for (unsigned int i = 0; i < " ++ toString f.width ++ "; ++i)",
   "            *age = (*age << " ++ toString f.width ++ ") | word.data[i];",
   "    } else if (!m->in_loop) {",
   "        return 0;",
   "    } else if (operand < " ++ toString f.reverse ++ ") {",
   "        *age = operand - " ++ toString f.ordinal ++ "U + m->ordinal;",
   "    } else if (operand < " ++ toString f.reg ++ ") {",
   "        if (operand - " ++ toString f.reverse ++ "U < m->ordinal)",
   "            return 0;",
   "        *age = operand - " ++ toString f.reverse ++ "U - m->ordinal;",
   "    } else if (operand >= " ++ toString f.double ++ " && operand < " ++ toString f.doubleEnd ++ ") {",
   "        *age = operand - " ++ toString f.double ++ "U + 2U * m->ordinal;",
   "    } else {",
   "        return 0;",
   "    }",
   "    return 1;",
   "}"]

private def rs_deque_opText (f : Format) : List String :=
  ["_Bool rs_deque_op(Machine *m, Reader *r, unsigned int kind, unsigned int reg) {",
   "    enum {",
   "        READ,",
   "        WRITE,",
   "        PUSH,",
   "        POP,",
   "        POPFRONT,",
   "        COUNT,",
   "        BWRITE",
   "    };",
   "    unsigned int op, bank;",
   "    if (kind < " ++ toString f.extended ++ ") {",
   "        op = (kind - " ++ toString f.ordinal ++ ") >> " ++ toString f.shift ++ ";",
   "        bank = kind & " ++ toString f.mask ++ ";",
   "    } else {",
   "        uint8_t id;",
   "        if (!rs_byte(r, &id))",
   "            return 0;",
   "        op = kind - " ++ toString f.extended ++ ";",
   "        bank = id;",
   "    }",
   "    Deques *d = m->deques;",
   "    if (bank >= d->count)",
   "        return 0;",
   "    RsSpan value;",
   "    switch (op) {",
   "      case READ:",
   "      case BWRITE:",
   "        {",
   "            uint8_t operand;",
   "            uint64_t age;",
   "            if (!rs_byte(r, &operand) || !deque_age(m, r, operand, &age))",
   "                return 0;",
   "            if (op == READ)",
   "                return deque_read(m, bank, age, &value) && rs_write_value(m, reg, value);",
   "            DequeBank *target = &d->banks[bank];",
   "            return age < target->count && read_cell(m, reg, &value) && debit(m, units(value.len, " ++ toString f.unit ++ ")) && deque_store(d, target, target->count - 1 - (uint32_t)age, value);",
   "        }",
   "      case WRITE:",
   "      case PUSH:",
   "        return read_cell(m, reg, &value) && debit(m, units(value.len, " ++ toString f.unit ++ ")) && deque_push(d, bank, value, op == WRITE);",
   "      case POP:",
   "      case POPFRONT:",
   "        return deque_pop(d, bank, op == POPFRONT, &value) && debit(m, units(value.len, " ++ toString f.unit ++ ")) && rs_write_value(m, reg, value);",
   "      case COUNT:",
   "        {",
   "            uint32_t n = d->banks[bank].count;",
   "            uint8_t word[" ++ toString f.width ++ "] = {0, 0, 0, 0, (uint8_t)(n >> 24), (uint8_t)(n >> 16), (uint8_t)(n >> 8), (uint8_t)n};",
   "            return rs_write_value(m, reg, (RsSpan){word, sizeof (word)});",
   "        }",
   "      default:",
   "        return 0;",
   "    }",
   "}"]

private def layout : {f : Format //
    memoryLines! "deque_age" = deque_ageText f ∧ memoryLines! "rs_deque_op" = rs_deque_opText f} :=
  ⟨⟨64,128,192,208,240,255,160,4,15,8,8⟩, by constructor <;> decide +kernel⟩

/-- Addressing and age immediates are consumed by the framing cursor before
the evaluator runs. The short bank number occupies its low nibble. -/
def address (kind : Nat) (tail : Bytes) : Option (Nat × Bytes) :=
  if kind < layout.val.extended then some (kind &&& layout.val.mask, tail)
  else tail.head?.map (fun id => (id.toNat, tail.drop 1))

theorem address_eq (kind : Nat) (tail : Bytes) : address kind tail =
    (if kind ≥ 160 then match tail with | [] => none | id::bs => some (id.toNat,bs)
     else some (kind%16,tail)) := by
  have mask : kind &&& 15 = kind%16 := Nat.and_two_pow_sub_one_eq_mod kind 4
  by_cases short : kind < 160 <;> cases tail <;> simp [address, layout, short, mask] <;> omega

private def magnitude (v : Bytes) : Option Nat := do
  guard (v.length = layout.val.width)
  return (WordBytes.read v false).toNat

private theorem magnitude_eq (v : Bytes) : magnitude v = (do
    guard (v.length = 8)
    return unsigned v) := by
  by_cases len : v.length = 8
  · have fits := unsigned_lt v
    rw [len] at fits
    simp [magnitude, layout, len, WordBytes.read_eq, UInt64.toNat_ofNat_of_lt' fits, guard]
  · simp [magnitude, layout, len, guard, failure]

def age (ord : Option Nat) (operand : UInt8) (extended : Nat) : Op Nat := do
  let n := operand.toNat
  let f := layout.val
  if n < f.ordinal then return n
  if n = f.escaped then return extended
  if f.reg ≤ n ∧ n < f.reg + cEnumValue! "RS_REGISTERS" then
    let bytes ← MemoryServices.source ord (n-f.reg).toUInt8
    liftM (magnitude bytes)
  else
    let i ← liftM ord
    if n < f.reverse then return n-f.ordinal+i
    if n < f.reg then
      if n-f.reverse < i then failure else return n-f.reverse-i
    guard (f.double ≤ n ∧ n < f.doubleEnd)
    return n-f.double+2*i

private theorem liftedMagnitude (v : Bytes) :
    (liftM (magnitude v) : Op Nat) = (do guard (v.length = 8); return unsigned v) := by
  rw [magnitude_eq]
  by_cases ok : v.length = 8 <;> simp [guard, ok, failure] <;> rfl

theorem age_eq (ord : Option Nat) (operand : UInt8) (extra : Nat) :
    age ord operand extra = bankAge ord operand extra := by
  unfold age bankAge
  let n := operand.toNat
  by_cases small : n < 64
  · simp [layout, show operand.toNat = n from rfl, small]
  by_cases escaped : n = 255
  · simp [layout, show operand.toNat = n from rfl, escaped]
  by_cases reg : 192 ≤ n ∧ n < 207
  · simp [layout, show operand.toNat = n from rfl, small, escaped, reg, MemoryServices.source_eq,
      liftedMagnitude]
  simp only [layout, show operand.toNat = n from rfl, small, escaped, reg, ↓reduceIte]
  congr 1
  funext i
  by_cases lo : n-128 < i
  · have hi : ¬i ≤ n-128 := by omega
    simp [lo, hi, guard, failure]; rfl
  · have hi : i ≤ n-128 := by omega
    simp [lo, hi, guard]

private def countWord (n : UInt32) : Bytes :=
  [0,0,0,0,(n.toNat >>> 24).toUInt8,(n.toNat >>> 16).toUInt8,(n.toNat >>> 8).toUInt8,n.toNat.toUInt8]

private theorem countWord_eq (n : UInt32) : countWord n = ReleaseWords.word n.toNat := by
  have bound := n.toNat_lt
  have shift (s : Nat) (h : 32 ≤ s) : n.toNat >>> s = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) h)
  simp [countWord, ReleaseWords.word, bigEndian, List.range_succ, shift]

/-- The header has consumed the optional bank ID, byte age, and (for
0xff) ULEB32. This switch starts at the C bank-count guard. -/
def bankOp (ord : Option Nat) (dst kind id : Nat) (arg : Option (UInt8 × Nat)) : Op Unit := do
  guard (dst < 15)
  let n ← bankCount id
  let op := if kind < layout.val.extended then (kind-layout.val.ordinal) >>> layout.val.shift else kind-layout.val.extended
  match op with
  | 0 =>
    let (operand,extended) ← liftM arg
    let a ← age ord operand extended
    MemoryServices.write dst (← MemoryServices.read id a)
  | 1 | 2 =>
    let v ← MemoryServices.source ord dst.toUInt8
    debit ((v.length + (layout.val.unit-1))/layout.val.unit)
    push id (op = 1) v
  | 3 | 4 =>
    let v ← pop id (op = 4)
    debit ((v.length + (layout.val.unit-1))/layout.val.unit)
    MemoryServices.write dst v
  | 5 => MemoryServices.write dst (countWord n.toUInt32)
  | 6 =>
    let (operand,extended) ← liftM arg
    let a ← age ord operand extended
    let v ← MemoryServices.source ord dst.toUInt8
    debit ((v.length + (layout.val.unit-1))/layout.val.unit)
    ReleaseMachine.replace id a v
  | _ => failure

theorem bankOp_eq (ord : Option Nat) (dst kind id : Nat) (arg : Option (UInt8 × Nat)) :
    bankOp ord dst kind id arg = ReleaseMachine.bankOp ord dst kind id arg := by
  simp [bankOp, ReleaseMachine.bankOp, layout, Nat.shiftRight_eq_div_pow, countWord_eq, age_eq,
    MemoryServices.read_eq, MemoryServices.source_eq, MemoryServices.write_eq, units]
  rfl

theorem count_is_exact (len : Nat) (bounded : len ≤ 520000) : len.toUInt32.toNat = len :=
  UInt32.toNat_ofNat_of_lt' (by change len < 4294967296; omega)

end RegScript.CSource.DeclaredBankOps
