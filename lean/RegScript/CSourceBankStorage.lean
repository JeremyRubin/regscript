import RegScript.BankArena
import RegScript.BankRemoval

namespace RegScript.CSource.DeclaredBanks
open RegScript.BankStorage
open Lean Elab Term

structure Format where
  lo : Nat
  hi : Nat
  header : Nat
  bits : Nat
  unit : Nat

private def deque_slotText := r#"static uint8_t *deque_slot(const Deques *d, const DequeBank *bank, uint32_t forward) {
    return d->arena + bank->offset + deque_index(bank, forward) * bank->stride;
}"#

private def deque_valueText := r#"static RsSpan deque_value(const Deques *d, const DequeBank *bank, uint32_t forward) {
    const uint8_t *slot = deque_slot(d, bank, forward);
    if (bank->stride == bank->width)
        return (RsSpan){slot, bank->width};
    size_t size = (unsigned int)slot[LO] | ((unsigned int)slot[HI] << BITS);
    return (RsSpan){slot + HEADER, size};
}"#

private def deque_storeText := r#"static _Bool deque_store(Deques *d, DequeBank *bank, uint32_t forward, RsSpan value) {
    _Bool fixed = bank->stride == bank->width;
    if (value.len > bank->width || (fixed && value.len != bank->width))
        return 0;
    uint8_t *slot = deque_slot(d, bank, forward);
    if (!fixed) {
        slot[LO] = (uint8_t)value.len;
        slot[HI] = (uint8_t)(value.len >> BITS);
        slot += HEADER;
    }
    if (value.len)
        memmove(slot, value.data, value.len);
    return 1;
}"#

private def deque_pushText := r#"static _Bool deque_push(Deques *d, unsigned int id, RsSpan value, _Bool overwrite) {
    if (id >= d->count)
        return 0;
    DequeBank *bank = &d->banks[id];
    if ((!overwrite && bank->count == bank->capacity) || !deque_store(d, bank, bank->count, value))
        return 0;
    if (bank->count < bank->capacity)
        ++bank->count;
    else
        bank->first = deque_index(bank, 1);
    return 1;
}"#

private def deque_popText := r#"static _Bool deque_pop(Deques *d, unsigned int id, _Bool oldest, RsSpan *out) {
    if (id >= d->count || !d->banks[id].count)
        return 0;
    DequeBank *bank = &d->banks[id];
    *out = deque_value(d, bank, oldest ? 0 : bank->count - 1);
    if (oldest)
        bank->first = deque_index(bank, 1);
    --bank->count;
    return 1;
}"#

private def rs_deque_peekText := r#"_Bool rs_deque_peek(const Deques *d, unsigned int id, uint64_t age, RsSpan *out) {
    if (id >= d->count || age >= d->banks[id].count)
        return 0;
    const DequeBank *bank = &d->banks[id];
    *out = deque_value(d, bank, bank->count - 1 - (uint32_t)age);
    return 1;
}"#

private def deque_stack_atText := r#"static _Bool deque_stack_at(Machine *m, size_t age, _Bool remove, RsSpan *out) {
    Deques *d = m->deques;
    if (!deque_read(m, 0, age, out))
        return 0;
    if (!remove)
        return 1;
    DequeBank *bank = &d->banks[0];
    if (age) {
        if (!debit(m, age * units(bank->stride, UNIT)))
            return 0;
        memcpy(d->removed, out->data, out->len);
        out->data = d->removed;
        uint32_t pos = bank->count - 1 - (uint32_t)age;
        for (; pos + 1 < bank->count; ++pos)
            memcpy(deque_slot(d, bank, pos), deque_slot(d, bank, pos + 1), bank->stride);
    }
    --bank->count;
    return 1;
}"#

private def spelling (f : Format) (s : String) :=
  let s := s.replace "[LO]" ("[" ++ toString f.lo ++ "]")
  let s := s.replace "[HI]" ("[" ++ toString f.hi ++ "]")
  let s := s.replace "HEADER" (toString f.header)
  let s := s.replace "BITS" (toString f.bits)
  s.replace "UNIT" (toString f.unit)

private def sourceFormat (file : String) : IO Format := do
  let f : Format := ⟨0,1,2,8,8⟩
  for (name, expected) in [("deque_slot", deque_slotText), ("deque_value", deque_valueText), ("deque_store", deque_storeText), ("deque_push", deque_pushText), ("deque_pop", deque_popText), ("rs_deque_peek", rs_deque_peekText), ("deque_stack_at", deque_stack_atText)] do
    let body ← clangDefinition name file "memory.c" #["-D_FORTIFY_SOURCE=0"]
    unless body == spelling f expected do throw <| IO.userError s!"unsupported {name}: {body}"
  return f

elab "bankFormat!" : term => do
  let f ← sourceFormat (← getFileName)
  return mkAppN (mkConst ``Format.mk) #[mkNatLit f.lo, mkNatLit f.hi, mkNatLit f.header,
    mkNatLit f.bits, mkNatLit f.unit]

def format : Format := bankFormat!

/-- Backed source bytes are snapshotted by memmove. The register and byte
services ensure writes to a variable slot's two-byte header cannot alias
the borrowed payload. The payload itself may overlap its destination. -/
def put (s : Shape) (old : Slot) (v : Bytes) (k : Nat) : UInt8 :=
  let fixed := s.stride = s.width
  let start := if fixed then 0 else format.header
  if !fixed && k == format.lo then v.length.toUInt8
  else if !fixed && k == format.hi then (v.length >>> format.bits).toUInt8
  else v[k-start]?.getD (old k)

theorem put_eq (s : Shape) (old : Slot) (v : Bytes) : put s old v = writeValue s old v := by
  funext k
  cases h : s.isVariable <;> simp [put, format, writeValue, Shape.stride, h, Nat.shiftRight_eq_div_pow]

structure Resident where
  arena : Arena
  first : Nat
  count : Nat

def Resident.view (r : Resident) (offset : Nat) (s : Shape) : Ring :=
  ⟨r.first, r.count, project r.arena offset s.stride⟩

/-- The bank ID has already selected a descriptor. The failing-ID branch
rejects before either the resident or the logical bank is consulted. -/
private def denied (r : Resident) (s : Shape) (ow : Bool) (v : Bytes) : Bool :=
  let fixed := s.stride == s.width
  v.length > s.width || (fixed && v.length != s.width) || (!ow && r.count == s.capacity)

private theorem gate_eq (r : Resident) (s : Shape) (ow : Bool) (v : Bytes) :
    Bool.not (denied r s ow v) = (s.accepts v && (ow || r.count != s.capacity)) := by
  cases var : s.isVariable <;> cases ow <;> by_cases h : r.count = s.capacity <;>
    by_cases a : v.length = s.width <;> by_cases b : v.length ≤ s.width <;>
    simp_all [denied, Shape.stride, Shape.accepts, bne_eq, Bool.beq_eq_decide_eq, Nat.not_lt_of_ge]

def push (r : Resident) (offset : Nat) (s : Shape) (ow : Bool) (v : Bytes) : Option Resident := do
  guard (Bool.not (denied r s ow v))
  let dest := Deque.index r.first r.count s.capacity
  let old := project r.arena offset s.stride dest
  let arena := replaceSlot r.arena offset s.stride dest (put s old v)
  if r.count < s.capacity then return ⟨arena,r.first,r.count+1⟩
  else return ⟨arena,Deque.index r.first 1 s.capacity,r.count⟩

theorem push_ring (r : Resident) (o : Nat) (s : Shape) (ow : Bool) (v : Bytes) :
    (push r o s ow v).map (·.view o s) = (r.view o s).push s ow v := by
  simp only [push, Ring.push, Resident.view, gate_eq, put_eq]
  by_cases ok : (s.accepts v && (ow || r.count != s.capacity)) = true
  · have store := store_refines r.arena o (Deque.index r.first r.count s.capacity) s v (Bool.and_eq_true_iff.mp ok).1
    by_cases space : r.count < s.capacity <;> simp [guard, ok, space, store]
  · simp [guard, ok, failure]

theorem push_list (r : Resident) (o : Nat) (s : Shape) (ow : Bool) (v : Bytes)
    (valid : (r.view o s).valid s) :
    (push r o s ow v).map (fun next => (next.view o s).view s) =
      BankStorage.push s ow v ((r.view o s).view s) := by
  rw [← push_eq _ _ _ _ valid, ← push_ring]
  simp [Function.comp_def]

end RegScript.CSource.DeclaredBanks
