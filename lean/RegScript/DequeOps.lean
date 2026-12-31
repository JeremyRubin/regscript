import RegScript.DequePrograms

/-! The bank instruction's tag list fixes both the C enum order and
the executable dispatch table. The framing pass supplies the trailing
ID, age selector and ULEB32 when required. -/
namespace RegScript.RestrictedC

inductive BankTag where
  | read | write | push | pop | popFront | count | bwrite | pushFront
  deriving DecidableEq

def BankTag.name : BankTag → String
  | .read => "READ" | .write => "WRITE" | .push => "PUSH" | .pop => "POP"
  | .popFront => "POPFRONT" | .count => "COUNT" | .bwrite => "BWRITE"
  | .pushFront => "PUSHFRONT"

structure BankOpProgram where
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
  tags : List BankTag
  countBytes : List (Option Nat)

def bankOpProgram : BankOpProgram :=
  ⟨0x40, 0x80, 0xc0, 0xd0, 0xf0, 0xff, 0xa0, 4, 15, 8, 8,
   [.read, .write, .push, .pop, .popFront, .count, .bwrite, .pushFront],
   [some 0, some 8, some 16, some 24, none, none, none, none]⟩

def BankOpProgram.address (p : BankOpProgram) (kind : Nat) (tail : List UInt8) :=
  if kind < p.extended then some (kind &&& p.mask, tail)
  else tail.head?.map (fun id => (id.toNat, tail.drop 1))

def BankOpProgram.opcode (p : BankOpProgram) (kind : Nat) :=
  if kind < p.extended then (kind-p.ordinal) >>> p.shift else kind-p.extended

def BankOpProgram.countWord (p : BankOpProgram) (n : UInt32) : List UInt8 :=
  p.countBytes.map fun shift => match shift with
    | none => 0
    | some bits => (n.toNat >>> bits).toUInt8

def BankOpProgram.age [Monad m] [Alternative m] (p : BankOpProgram) (registers : Nat)
    (ordinal : m Nat) (value : UInt8 → m Nat) (n extended : Nat) : m Nat := do
  if n < p.ordinal then return n
  if p.doubleEnd ≤ n ∧ n ≤ p.doubleEnd + 7 then
    return p.ordinal + (n-p.doubleEnd) + 8 * extended.toUInt8.toNat
  if n = p.escaped then return extended
  if p.reg ≤ n ∧ n < p.reg + registers then value (n-p.reg).toUInt8
  else
    let i ← ordinal
    if n < p.reverse then return n-p.ordinal+i
    if n < p.reg then
      if n-p.reverse < i then failure else return n-p.reverse-i
    guard (p.double ≤ n ∧ n < p.doubleEnd)
    return n-p.double+2*i

private def hx (n : Nat) := "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower

def dequeAgeC :=
  let p := bankOpProgram
  String.intercalate "\n" [
    "static bool deque_age(Machine *m, Reader *r, unsigned bank, uint8_t operand, uint64_t *age)", "{",
    "    if (operand < " ++ hx p.ordinal ++ ") {",
    "        *age = operand;",
    "    } else if (operand >= " ++ hx p.doubleEnd ++ " && operand <= " ++ hx (p.doubleEnd+7) ++ ") {",
    "        uint8_t upper;",
    "        if (!rs_byte(r, &upper)) return false;",
    s!"        *age = {p.ordinal}u + (operand - {hx p.doubleEnd}u) + 8u * upper;",
    "    } else if (operand == 0xf8) {",
    "        uint32_t selector, n;",
    "        unsigned bound;",
    "        return rs_uleb32(r, &selector) && rs_uleb32(r, &n) &&",
    "               rs_cursor(m->deques, selector, n, &bound, age) && bound == bank;",
    "    } else if (operand == " ++ hx p.escaped ++ ") {",
    "        uint32_t extended;",
    "        if (!rs_uleb32(r, &extended)) return false;",
    "        *age = extended;",
    "    } else if (operand >= " ++ hx p.reg ++ " && operand < " ++ hx p.reg ++ " + RS_REGISTERS) {",
    "        RsSpan word;",
    s!"        if (!read_cell(m, operand - {hx p.reg}, &word) || word.len != {p.width}) return false;",
    "        *age = 0;",
    s!"        for (unsigned i = 0; i < {p.width}; ++i) *age = (*age << 8) | word.data[{p.width - 1} - i];",
    "    } else if (!m->in_loop) {",
    "        return false;",
    "    } else if (operand < " ++ hx p.reverse ++ ") {",
    s!"        *age = operand - {hx p.ordinal}u + m->ordinal;",
    "    } else if (operand < " ++ hx p.reg ++ ") {",
    s!"        if (operand - {hx p.reverse}u < m->ordinal) return false;",
    s!"        *age = operand - {hx p.reverse}u - m->ordinal;",
    "    } else if (operand >= " ++ hx p.double ++ " && operand < " ++ hx p.doubleEnd ++ ") {",
    s!"        *age = operand - {hx p.double}u + 2u * m->ordinal;",
    "    } else {", "        return false;", "    }", "    return true;", "}"]

private def countByteC : Option Nat → String
  | none => "0"
  | some 0 => "(uint8_t)n"
  | some bits => s!"(uint8_t)(n >> {bits})"

def rsDequeOpC :=
  let p := bankOpProgram
  let bytes := p.countBytes.map countByteC
  String.intercalate "\n" [
    "bool rs_deque_op(Machine *m, Reader *r, unsigned kind, unsigned reg)", "{",
    "    enum { " ++ String.intercalate ", " (p.tags.map BankTag.name) ++ " };",
    "    unsigned op, bank;",
    "    if (kind < " ++ hx p.extended ++ ") {",
    s!"        op = (kind - {hx p.ordinal}) >> {p.shift};",
    s!"        bank = kind & {p.mask};",
    "    } else {", "        uint8_t id;",
    "        if (!rs_byte(r, &id)) return false;",
    s!"        op = kind - {hx p.extended};",
    "        if (op == PUSH && (id & 64)) {",
    "            op = PUSHFRONT;", "            id &= 0xbf;", "        }",
    "        bank = id;", "    }",
    "    Deques *d = m->deques;",
    "    if (bank >= d->count) return false;",
    "    RsSpan value;",
    "    switch (op) {",
    "    case READ: case BWRITE: {",
    "        uint8_t operand;", "        uint64_t age;",
    "        if (!rs_byte(r, &operand) || !deque_age(m, r, bank, operand, &age)) return false;",
    "        if (op == READ) return deque_read(m, bank, age, &value) && rs_write_value(m, reg, value);",
    "        DequeBank *target = &d->banks[bank];",
    s!"        return age < target->count && read_cell(m, reg, &value) && debit(m, units(value.len, {p.unit})) &&",
    "               deque_store(d, target, target->count - 1 - (uint32_t)age, value);",
    "    }", "    case PUSHFRONT: {",
    "        DequeBank *target = &d->banks[bank];",
    "        if (target->count == target->capacity || !read_cell(m, reg, &value) ||",
    s!"                !debit(m, units(value.len, {p.unit}))) return false;",
    "        target->first = target->first ? target->first - 1 : target->capacity - 1;",
    "        if (!deque_store(d, target, 0, value)) return false;",
    "        ++target->count;", "        return true;",
    "    }", "    case WRITE: case PUSH:",
    s!"        return read_cell(m, reg, &value) && debit(m, units(value.len, {p.unit})) &&",
    "               deque_push(d, bank, value, op == WRITE);",
    "    case POP: case POPFRONT:",
    s!"        return deque_pop(d, bank, op == POPFRONT, &value) && debit(m, units(value.len, {p.unit})) &&",
    "               rs_write_value(m, reg, value);",
    "    case COUNT: {",
    "        uint32_t n = d->banks[bank].count;",
    "        uint8_t word[" ++ toString bytes.length ++ "] = {" ++ String.intercalate ", " (bytes.take 6) ++ ",",
    "                           " ++ String.intercalate ", " (bytes.drop 6) ++ "};",
    "        return rs_write_value(m, reg, (RsSpan){word, sizeof(word)});",
    "    }", "    default: return false;", "    }", "}"]

end RegScript.RestrictedC
