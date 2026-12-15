import RegScript.CSourceFrontend

/-! Source templates for the declared (nonnull deques) memory path. The C
takes and writes of spans act on named cells or one of the projected live
bank records. All borrowed bytes in a group are captured before its write. -/
namespace RegScript.CSource.MemoryServices

elab "memoryLines!" name:str : term => do
  let body ← clangDefinition name.getString (← Lean.getFileName) "memory.c"
  return Lean.toExpr (body.splitOn "\n")

structure Format where
  small : List Nat
  smallLo : Nat
  smallHi : Nat
  zeroLo : Nat
  zeroHi : Nat
  ordinal : Nat
  bankLo : Nat
  bankHi : Nat
  bankShift : Nat
  modeMask : Nat
  ageMax : Nat
  newest : Nat
  groupLo : Nat
  groupHi : Nat
  limit : Nat
  unit : Nat

private def rs_sourceText (f : Format) : List String :=
  ["_Bool rs_source(Machine *m, uint8_t selector, RsSpan *out) {",
   "    static const uint8_t small[] = {" ++ String.intercalate ", " (f.small.map toString) ++ "};",
   "    static const uint8_t zeros[15] = {0};",
   "    if (selector < RS_REGISTERS)",
   "        return read_cell(m, selector, out);",
   "    if (selector >= " ++ toString f.smallLo ++ " && selector <= " ++ toString f.smallHi ++ ")",
   "        *out = (RsSpan){small + (selector - " ++ toString f.smallLo ++ "), 1};",
   "    else if (selector >= " ++ toString f.zeroLo ++ " && selector <= " ++ toString f.zeroHi ++ ")",
   "        *out = (RsSpan){zeros, selector - " ++ toString f.zeroLo ++ "U};",
   "    else if (selector == " ++ toString f.ordinal ++ " && m->in_loop)",
   "        *out = (RsSpan){&m->ordinal, 1};",
   "    else if (selector >= " ++ toString f.bankLo ++ " && selector <= " ++ toString f.bankHi ++ " && m->deques)",
   "        return deque_source(m, selector, out);",
   "    else",
   "        return 0;",
   "    return 1;",
   "}"]

private def rs_operandText (_ : Format) : List String :=
  ["_Bool rs_operand(Machine *m, Reader *r, RsSpan *out) {",
   "    uint8_t selector;",
   "    return rs_byte(r, &selector) && rs_source(m, selector, out);",
   "}"]

private def deque_sourceText (f : Format) : List String :=
  ["static _Bool deque_source(Machine *m, uint8_t selector, RsSpan *out) {",
   "    unsigned int id = (selector - " ++ toString f.bankLo ++ "U) >> " ++ toString f.bankShift ++ ";",
   "    unsigned int mode = selector & " ++ toString f.modeMask ++ "U;",
   "    if (mode <= " ++ toString f.ageMax ++ ")",
   "        return deque_read(m, id, mode, out);",
   "    if (!m->in_loop || id >= m->deques->count)",
   "        return 0;",
   "    uint32_t count = m->deques->banks[id].count;",
   "    if (m->ordinal >= count)",
   "        return 0;",
   "    return deque_read(m, id, mode == " ++ toString f.newest ++ " ? m->ordinal : count - 1 - m->ordinal, out);",
   "}"]

private def deque_readText (f : Format) : List String :=
  ["static _Bool deque_read(Machine *m, unsigned int id, uint64_t age, RsSpan *out) {",
   "    return rs_deque_peek(m->deques, id, age, out) && debit(m, units(out->len, " ++ toString f.unit ++ "));",
   "}"]

private def rs_write_valueText (_ : Format) : List String :=
  ["_Bool rs_write_value(Machine *m, unsigned int dst, RsSpan value) {",
   "    if (dst == RS_REGISTERS)",
   "        return push(m, 0, value);",
   "    if (dst >= RS_REGISTERS || value.len > RS_VALUE_BYTES)",
   "        return 0;",
   "    return write_cell(m, dst, value);",
   "}"]

private def pushText (_ : Format) : List String :=
  ["static _Bool push(Machine *m, _Bool alt, RsSpan value) {",
   "    if (m->deques)",
   "        return deque_push(m->deques, alt ? 1 : 0, value, 0);",
   "    if (value.len > RS_VALUE_BYTES || m->main_count + m->alt_count == RS_STACK_LIMIT)",
   "        return 0;",
   "    uint16_t id = alloc_cell(m);",
   "    size_t pos = alt ? RS_STACK_LIMIT - 1 - m->alt_count++ : m->main_count++;",
   "    m->w->order[pos] = id;",
   "    return write_cell(m, RS_REGISTERS + id, value);",
   "}"]

private def append_segmentText (f : Format) : List String :=
  ["static _Bool append_segment(Machine *m, uint8_t selector, RsSpan parts[" ++ toString f.limit ++ "], size_t *used) {",
   "    if (selector >= " ++ toString f.groupLo ++ " && selector <= " ++ toString f.groupHi ++ ") {",
   "        unsigned int k = selector - " ++ toString f.groupLo ++ " + 1;",
   "        if (m->deques) {",
   "            if (!m->deques->count || *used + k > " ++ toString f.limit ++ ")",
   "                return 0;",
   "            DequeBank *bank = &m->deques->banks[0];",
   "            if (k > bank->count)",
   "                return 0;",
   "            bank->count -= k;",
   "            for (unsigned int i = 0; i < k; ++i)",
   "                parts[(*used)++] = deque_value(m->deques, bank, bank->count + i);",
   "            return 1;",
   "        }",
   "        if (k > m->main_count || *used + k > " ++ toString f.limit ++ ")",
   "            return 0;",
   "        m->main_count -= (uint16_t)k;",
   "        for (unsigned int j = 0; j < k; ++j) {",
   "            uint16_t id = m->w->order[m->main_count + j];",
   "            if (!read_cell(m, RS_REGISTERS + id, &parts[(*used)++]))",
   "                return 0;",
   "            release_cell(m, id);",
   "        }",
   "    } else {",
   "        if (*used == " ++ toString f.limit ++ " || !rs_source(m, selector, &parts[*used]))",
   "            return 0;",
   "        ++*used;",
   "    }",
   "    return 1;",
   "}"]

private def rs_segmentsText (f : Format) : List String :=
  ["_Bool rs_segments(Machine *m, Reader *r, RsSpan parts[" ++ toString f.limit ++ "], size_t *count) {",
   "    uint8_t n;",
   "    if (!rs_byte(r, &n) || n > " ++ toString f.limit ++ " || !debit(m, units(n, " ++ toString f.unit ++ ")))",
   "        return 0;",
   "    size_t used = 0;",
   "    for (unsigned int i = 0; i < n; ++i) {",
   "        uint8_t selector;",
   "        if (!rs_byte(r, &selector) || !append_segment(m, selector, parts, &used))",
   "            return 0;",
   "    }",
   "    *count = used;",
   "    return debit(m, units(used, " ++ toString f.unit ++ "));",
   "}"]

def layout : {f : Format //
    memoryLines! "rs_source" = rs_sourceText f ∧
    memoryLines! "rs_operand" = rs_operandText f ∧
    memoryLines! "deque_source" = deque_sourceText f ∧
    memoryLines! "deque_read" = deque_readText f ∧
    memoryLines! "rs_write_value" = rs_write_valueText f ∧
    memoryLines! "push" = pushText f ∧
    memoryLines! "append_segment" = append_segmentText f ∧
    memoryLines! "rs_segments" = rs_segmentsText f} :=
  ⟨⟨List.range 16, 16, 31, 32, 47, 48, 64, 127, 3, 7, 5, 6, 128, 191, 64, 8⟩, by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel⟩

end RegScript.CSource.MemoryServices
