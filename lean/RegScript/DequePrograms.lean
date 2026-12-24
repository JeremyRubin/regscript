import RegScript.ChargePrograms

/-! Executable addressing and access operations for the declared bank arena.
The index is a C unsigned word, while offsets and source spans use the
bounded natural-number projection from the arena proof. -/
namespace RegScript.RestrictedC

inductive IndexExpr where
  | first | forward | capacity | index
  | add (a b : IndexExpr)
  | sub (a b : IndexExpr)
  | ifLt (a b yes no : IndexExpr)

structure IndexProgram where
  init : IndexExpr
  result : IndexExpr

def indexProgram : IndexProgram :=
  ⟨.add .first .forward, .ifLt .index .capacity .index (.sub .index .capacity)⟩

private def IndexExpr.eval (first forward capacity index : UInt32) : IndexExpr → UInt32
  | .first => first
  | .forward => forward
  | .capacity => capacity
  | .index => index
  | .add a b => a.eval first forward capacity index + b.eval first forward capacity index
  | .sub a b => a.eval first forward capacity index - b.eval first forward capacity index
  | .ifLt a b yes no =>
    if a.eval first forward capacity index < b.eval first forward capacity index then
      yes.eval first forward capacity index
    else no.eval first forward capacity index

def IndexProgram.eval (p : IndexProgram) (first forward capacity : UInt32) : UInt32 :=
  p.result.eval first forward capacity (p.init.eval first forward capacity 0)

private def IndexExpr.render : IndexExpr → String
  | .first => "bank->first"
  | .forward => "forward"
  | .capacity => "bank->capacity"
  | .index => "index"
  | .add a b => a.render ++ " + " ++ b.render
  | .sub a b => a.render ++ " - " ++ b.render
  | .ifLt a b yes no => a.render ++ " < " ++ b.render ++ " ? " ++ yes.render ++ " : " ++ no.render

def dequeIndexC := String.intercalate "\n" [
  "static uint32_t deque_index(const DequeBank *bank, uint32_t forward)", "{",
  "    uint32_t index = " ++ indexProgram.init.render ++ ";",
  "    return " ++ indexProgram.result.render ++ ";", "}"]

inductive OffsetExpr where
  | offset | index | stride
  | add (a b : OffsetExpr)
  | mul (a b : OffsetExpr)

def slotProgram := OffsetExpr.add .offset (.mul .index .stride)

def OffsetExpr.eval (offset stride index : Nat) : OffsetExpr → Nat
  | .offset => offset
  | .index => index
  | .stride => stride
  | .add a b => a.eval offset stride index + b.eval offset stride index
  | .mul a b => a.eval offset stride index * b.eval offset stride index

private def OffsetExpr.render : OffsetExpr → String
  | .offset => "bank->offset"
  | .index => "deque_index(bank, forward)"
  | .stride => "bank->stride"
  | .add a b => a.render ++ " + " ++ b.render
  | .mul a b => a.render ++ " * " ++ b.render

def dequeSlotC := String.intercalate "\n" [
  "static uint8_t *deque_slot(const Deques *d, const DequeBank *bank, uint32_t forward)", "{",
  "    return d->arena + " ++ slotProgram.render ++ ";", "}"]

/-- Read and write must agree on the prefix and the start of the payload.
The fixed-width path has no header. -/
structure SlotCodec where
  lo : Nat
  hi : Nat
  header : Nat
  bits : Nat

def SlotCodec.payload (p : SlotCodec) (m : Nat → UInt8) (base stride width : Nat) : List UInt8 :=
  if stride = width then List.ofFn fun i : Fin width => m (base+i.val)
  else
    let len := (m (base+p.lo)).toNat ||| ((m (base+p.hi)).toNat <<< p.bits)
    List.ofFn fun i : Fin len => m (base+p.header+i.val)

def SlotCodec.put (p : SlotCodec) (stride width : Nat) (old : Nat → UInt8)
    (v : List UInt8) (k : Nat) : UInt8 :=
  let fixed := stride = width
  let start := if fixed then 0 else p.header
  if !fixed && k == p.lo then v.length.toUInt8
  else if !fixed && k == p.hi then (v.length >>> p.bits).toUInt8
  else v[k-start]?.getD (old k)

def SlotCodec.reject (stride width length : Nat) : Bool :=
  length > width || (stride == width && length != width)

end RegScript.RestrictedC

def RegScript.CSource.DeclaredBanks.format : RegScript.RestrictedC.SlotCodec := ⟨0, 1, 2, 8⟩

namespace RegScript.RestrictedC
open CSource.DeclaredBanks (format)

def dequeValueC := String.intercalate "\n" [
  "static RsSpan deque_value(const Deques *d, const DequeBank *bank, uint32_t forward)", "{",
  "    const uint8_t *slot = deque_slot(d, bank, forward);",
  "    if (d->default_lengths)",
  "        return (RsSpan){slot, d->default_lengths[deque_index(bank, forward)]};",
  "    if (bank->stride == bank->width) return (RsSpan){slot, bank->width};",
  s!"    size_t size = (unsigned)slot[{format.lo}] | ((unsigned)slot[{format.hi}] << {format.bits});",
  "    return (RsSpan){slot + " ++ toString format.header ++ ", size};", "}"]

def dequeStoreC := String.intercalate "\n" [
  "static bool deque_store(Deques *d, DequeBank *bank, uint32_t forward, RsSpan value)", "{",
  "    bool fixed = !d->default_lengths && bank->stride == bank->width;",
  "    if (value.len > bank->width || (fixed && value.len != bank->width)) return false;",
  "    uint8_t *slot = deque_slot(d, bank, forward);",
  "    if (d->default_lengths) {",
  "        d->default_lengths[deque_index(bank, forward)] = (uint16_t)value.len;",
  "    } else if (!fixed) {",
  s!"        slot[{format.lo}] = (uint8_t)value.len;",
  s!"        slot[{format.hi}] = (uint8_t)(value.len >> {format.bits});",
  s!"        slot += {format.header};", "    }",
  "    if (value.len) memmove(slot, value.data, value.len);", "    return true;", "}"]

inductive RingPosition where
  | oldest (offset : Nat)
  | newest (distance : Nat)
  | age (distance : Nat)
  | append

def RingPosition.eval (count age : Nat) : RingPosition → Nat
  | .oldest n => n
  | .newest n => count - n
  | .age n => count - n - age
  | .append => count

private def RingPosition.render : RingPosition → String
  | .oldest n => toString n
  | .newest n => s!"bank->count - {n}"
  | .age n => s!"bank->count - {n} - (uint32_t)age"
  | .append => "bank->count"

structure RingProgram where
  push : RingPosition
  front : RingPosition
  back : RingPosition
  peek : RingPosition
  step : Nat

def ringProgram : RingProgram := ⟨.append, .oldest 0, .newest 1, .age 1, 1⟩

def RingProgram.popAt (p : RingProgram) (count : Nat) (front : Bool) :=
  if front then p.front.eval count 0 else p.back.eval count 0

def RingProgram.advance (p : RingProgram) (index : Nat → Nat → Nat → Nat)
    (first capacity : Nat) := index first p.step capacity

def dequePushC := String.intercalate "\n" [
  "static bool deque_push(Deques *d, unsigned id, RsSpan value, bool overwrite)", "{",
  "    if (id >= d->count) return false;", "    DequeBank *bank = &d->banks[id];",
  "    if ((!overwrite && bank->count == bank->capacity) ||",
  s!"        !deque_store(d, bank, {ringProgram.push.render}, value)) return false;",
  "    if (bank->count < bank->capacity) ++bank->count;",
  s!"    else bank->first = deque_index(bank, {ringProgram.step});", "    return true;", "}"]

def dequePopC := String.intercalate "\n" [
  "static bool deque_pop(Deques *d, unsigned id, bool oldest, RsSpan *out)", "{",
  "    if (id >= d->count || !d->banks[id].count) return false;",
  "    DequeBank *bank = &d->banks[id];",
  s!"    *out = deque_value(d, bank, oldest ? {ringProgram.front.render} : {ringProgram.back.render});",
  s!"    if (oldest) bank->first = deque_index(bank, {ringProgram.step});",
  "    --bank->count;", "    return true;", "}"]

def rsDequePeekC := String.intercalate "\n" [
  "bool rs_deque_peek(const Deques *d, unsigned id, uint64_t age, RsSpan *out)", "{",
  "    if (id >= d->count || age >= d->banks[id].count) return false;",
  "    const DequeBank *bank = &d->banks[id];",
  s!"    *out = deque_value(d, bank, {ringProgram.peek.render});", "    return true;", "}"]

inductive BankRead where
  | peek
  | charge (prior : BankRead) (unit : Nat)

def dequeReadProgram := BankRead.charge .peek 8

/-- A bank read returns the original span. Charging it only needs
its length, so callers can retain a pointer into the workspace. -/
def BankRead.eval [Monad m] {α : Type} (length : α → Nat) (peek : m α)
    (debit : Nat → m Unit) : BankRead → m α
  | .peek => peek
  | .charge prior width => do
    let v ← prior.eval length peek debit
    debit (unitsProgram.eval (length v) width)
    return v

private def BankRead.render : BankRead → String
  | .peek => "rs_deque_peek(m->deques, id, age, out)"
  | .charge prior n => prior.render ++ s!" && debit(m, units(out->len, {n}))"

def dequeReadC := String.intercalate "\n" [
  "static bool deque_read(Machine *m, unsigned id, uint64_t age, RsSpan *out)", "{",
  "    return " ++ dequeReadProgram.render ++ ";", "}"]

structure BankSelector where
  base : Nat
  shift : Nat
  mask : Nat
  ageMax : Nat
  newest : Nat

def selectorProgram : BankSelector := ⟨0x40, 3, 7, 5, 6⟩

def BankSelector.address (p : BankSelector) (i : Nat) :=
  ((i-p.base) >>> p.shift, i &&& p.mask)

def BankSelector.lookup [Monad m] [Alternative m] (p : BankSelector)
    (mode : Nat) (ordinal count : m Nat) (read : Nat → m α) : m α := do
  if mode ≤ p.ageMax then read mode
  else
    let i ← ordinal
    let n ← count
    guard (i < n)
    read (if mode = p.newest then i else n-1-i)

def dequeSourceC :=
  let p := selectorProgram
  let base := String.ofList (Nat.toDigits 16 p.base)
  String.intercalate "\n" [
    "static bool deque_source(Machine *m, uint8_t selector, RsSpan *out)", "{",
    s!"    unsigned id = (selector - 0x{base}u) >> {p.shift};",
    s!"    unsigned mode = selector & {p.mask}u;",
    s!"    if (mode <= {p.ageMax}) return rs_deque_peek(m->deques, id, mode, out);",
    "    if (!m->in_loop || id >= m->deques->count) return false;",
    "    uint32_t count = m->deques->banks[id].count;",
    "    if (m->ordinal >= count) return false;",
    s!"    return rs_deque_peek(m->deques, id, mode == {p.newest} ? m->ordinal : count - 1 - m->ordinal, out);", "}"]

end RegScript.RestrictedC
