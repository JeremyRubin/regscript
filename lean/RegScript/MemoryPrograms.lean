import RegScript.ChargePrograms

/-! Declared executions route pushes to a deque. The C functions retain
the ordinary stack branch, which is also checked in the imported trees. -/
namespace RegScript.RestrictedC

structure WriteProgram where
  alt : Bool
  bank : Nat
  overwrite : Bool

def writeProgram : WriteProgram := ⟨false, 0, false⟩

def WriteProgram.eval [Alternative m] {α : Type} (p : WriteProgram) (registers limit dst len : Nat)
    (push : Nat → Bool → m α) (store : dst < registers → len ≤ limit → m α) : m α :=
  if dst = registers then
    if p.alt then failure else push p.bank p.overwrite
  else if bad : dst ≥ registers ∨ len > limit then failure
  else store (by omega) (by omega)

def pushC := String.intercalate "\n" [
  "static bool push(Machine *m, bool alt, RsSpan value)", "{",
  s!"    if (m->deques) return !alt && deque_push(m->deques, {writeProgram.bank}, value, {writeProgram.overwrite});",
  "    if (value.len > RS_VALUE_BYTES || m->main_count + m->alt_count == RS_STACK_LIMIT) return false;",
  "    uint16_t id = alloc_cell(m);",
  "    size_t pos = alt ? RS_STACK_LIMIT - 1 - m->alt_count++ : m->main_count++;",
  "    m->w->order[pos] = id;",
  "    return write_cell(m, RS_REGISTERS + id, value);", "}"]

def rsWriteValueC := String.intercalate "\n" [
  "bool rs_write_value(Machine *m, unsigned dst, RsSpan value)", "{",
  s!"    if (dst == RS_REGISTERS) return push(m, {writeProgram.alt}, value);",
  "    if (dst >= RS_REGISTERS || value.len > RS_VALUE_BYTES) return false;",
  "    return write_cell(m, dst, value);", "}"]

structure SegmentProgram where
  groupLo : Nat
  groupHi : Nat
  bank : Nat
  limit : Nat
  unit : Nat

def segmentProgram : SegmentProgram := ⟨0x80, 0xbf, 0, 64, 8⟩

def SegmentProgram.append (p : SegmentProgram) (sel : UInt8)
    (group : Nat → Nat → α) (one : α) : α :=
  let i := sel.toNat
  if p.groupLo ≤ i ∧ i ≤ p.groupHi then group p.bank (i - p.groupLo + 1)
  else one

def SegmentProgram.list [Monad m] [Alternative m] (p : SegmentProgram) (n : Nat)
    (read : m UInt8) (debit : Nat → m Unit) (append : List α → UInt8 → m (List α)) : m (List α) := do
  guard (n ≤ p.limit)
  debit (unitsProgram.eval n p.unit)
  let parts ← (List.range n).foldlM (init := []) fun parts _ => do
    append parts (← read)
  debit (unitsProgram.eval parts.length p.unit)
  return parts

def SegmentProgram.loop [Monad m] [Alternative m] (p : SegmentProgram)
    (read : m UInt8) (debit : Nat → m Unit) (append : List α → UInt8 → m (List α)) : m (List α) := do
  p.list (← read).toNat read debit append

private def hx (n : Nat) := "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower

def appendSegmentC :=
  let p := segmentProgram
  String.intercalate "\n" [
    s!"static bool append_segment(Machine *m, uint8_t selector, RsSpan parts[{p.limit}], size_t *used)", "{",
    s!"    if (selector >= {hx p.groupLo} && selector <= {hx p.groupHi}) " ++ "{",
    s!"        unsigned k = selector - {hx p.groupLo} + 1;",
    "        if (m->deques) {",
    s!"            if (!m->deques->count || *used + k > {p.limit}) return false;",
    s!"            DequeBank *bank = &m->deques->banks[{p.bank}];",
    "            if (k > bank->count) return false;", "            bank->count -= k;",
    "            for (unsigned i = 0; i < k; ++i)",
    "                parts[(*used)++] = deque_value(m->deques, bank, bank->count + i);",
    "            return true;", "        }",
    s!"        if (k > m->main_count || *used + k > {p.limit}) return false;",
    "        m->main_count -= (uint16_t)k;",
    "        for (unsigned j = 0; j < k; ++j) {",
    "            uint16_t id = m->w->order[m->main_count + j];",
    "            if (!read_cell(m, RS_REGISTERS + id, &parts[(*used)++])) return false;",
    "            release_cell(m, id);", "        }", "    } else {",
    s!"        if (*used == {p.limit} || !rs_source(m, selector, &parts[*used])) return false;",
    "        ++*used;", "    }", "    return true;", "}"]

def rsSegmentsC :=
  let p := segmentProgram
  String.intercalate "\n" [
    s!"bool rs_segments(Machine *m, Reader *r, RsSpan parts[{p.limit}], size_t *count)", "{",
    "    uint8_t n;",
    "    return rs_byte(r, &n) && rs_segment_list(m, r, parts, count, n);", "}"]

def rsSegmentListC :=
  let p := segmentProgram
  String.intercalate "\n" [
    s!"bool rs_segment_list(Machine *m, Reader *r, RsSpan parts[{p.limit}], size_t *count, unsigned n)", "{",
    s!"    if (n > {p.limit} || !debit(m, units(n, {p.unit}))) return false;",
    "    size_t used = 0;", "    for (unsigned i = 0; i < n; ++i) {",
    "        uint8_t selector;",
    "        if (!rs_byte(r, &selector) || !append_segment(m, selector, parts, &used)) return false;",
    "    }", "    *count = used;", s!"    return debit(m, units(used, {p.unit}));", "}"]

end RegScript.RestrictedC
