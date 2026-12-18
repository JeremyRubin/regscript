import RegScript.CSourceFrontend
import RegScript.OperandTrees
import RegScript.DequeTrees

/-! Source templates for the declared (nonnull deques) memory path. The C
takes and writes of spans act on named cells or one of the projected live
bank records. All borrowed bytes in a group are captured before its write. -/
namespace RegScript.CSource.MemoryServices

elab "memoryLines!" name:str : term => do
  let body ← clangDefinition name.getString (← Lean.getFileName) "memory.c"
  return Lean.toExpr (body.splitOn "\n")

structure Format where
  groupLo : Nat
  groupHi : Nat
  limit : Nat
  unit : Nat

theorem source_tree : ∃ size32,
    cTree! "memory.c" "rs_source" [] = RestrictedC.sourceProgram.tree size32 := by
  first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

set_option maxRecDepth 2048 in
theorem operand_tree : cTree! "memory.c" "rs_operand" [] = RestrictedC.operandProgram.tree := rfl

set_option maxRecDepth 4096 in
theorem read_tree : cTree! "memory.c" "deque_read" [] = RestrictedC.dequeReadProgram.tree := rfl

set_option maxRecDepth 4096 in
theorem bank_selector_tree :
    cTree! "memory.c" "deque_source" [] = RestrictedC.selectorProgram.tree := rfl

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
   "        return !alt && deque_push(m->deques, 0, value, 0);",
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
    memoryLines! "rs_write_value" = rs_write_valueText f ∧
    memoryLines! "push" = pushText f ∧
    memoryLines! "append_segment" = append_segmentText f ∧
    memoryLines! "rs_segments" = rs_segmentsText f} :=
  ⟨⟨128, 191, 64, 8⟩, by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel⟩

end RegScript.CSource.MemoryServices
