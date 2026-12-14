#include "../internal.h"
#include <assert.h>
#include <stdlib.h>

extern uint16_t regscript_operand_size(uint8_t, uint8_t, uint16_t);
extern uint8_t regscript_operand_byte(uint8_t, uint8_t, uint8_t);
extern uint8_t nondet_u8(void);
extern size_t nondet_size(void);
extern Machine nondet_machine(void);

int main(void)
{
    size_t physical = nondet_size(), end = nondet_size(), start = nondet_size();
    __CPROVER_assume(start <= end && end <= physical && physical <= 4000000);
    uint8_t *program = physical ? malloc(physical) : NULL;
    if (physical) {
        assert(program);
        __CPROVER_havoc_object(program);
    }
    Reader reader = {{program, end}, start};
    Machine m = nondet_machine();
    m.deques = NULL;
    const unsigned width = PROOF_INLINE_WIDTH;
    const size_t workspace_size = nondet_size();
    __CPROVER_assume(workspace_size >= sizeof(RsWorkspace) + RS_REGISTERS * width);
    __CPROVER_assume(workspace_size <= sizeof(RsWorkspace) + (RS_REGISTERS + RS_STACK_LIMIT) * RS_VALUE_BYTES);
    RsWorkspace *w = malloc(workspace_size);
    assert(w);
    __CPROVER_havoc_object(w);
    w->cell_width = width;
    m.w = w;

    const unsigned requested = nondet_u8() % 4;
    const unsigned view = nondet_u8() % 3;
    const size_t byte = nondet_size(), wi = nondet_size(), mi = nondet_size(), pi = nondet_size();
    __CPROVER_assume(wi < workspace_size && mi < sizeof(m));
    const uint8_t old_w = ((uint8_t *)w)[wi], old_m = ((uint8_t *)&m)[mi];
    const uint8_t old_program = pi < physical ? program[pi] : 0;
    const bool in_loop = m.in_loop;
    const uint8_t ordinal = m.ordinal;
    uint8_t held_selector = 0, held_byte = 0;
    uint16_t held_length = 0;
    RsSpan held = {0};
    unsigned success = 0;
    size_t next = start;
    for (unsigned i = 0; i < requested; ++i) {
        bool present = next < end;
        uint8_t selector = present ? program[next++] : 0;
        uint16_t length = present && selector < RS_REGISTERS ? w->length[selector] : 0;
        __CPROVER_assume(length <= width);
        uint16_t size = regscript_operand_size(selector, in_loop, length);
        if (i == view) {
            held_selector = selector;
            held_length = length;
            if (selector < RS_REGISTERS && byte < length) {
                held_byte = w->payload[selector * width + byte];
            }
        }
        RsSpan value;
        bool ok = rs_operand(&m, &reader, &value);
        assert(reader.bytes.data == program && reader.bytes.len == end && reader.pos == next);
        assert(ok == (present && size != UINT16_MAX));
        assert(((uint8_t *)&m)[mi] == old_m && ((uint8_t *)w)[wi] == old_w);
        if (pi < physical) assert(program[pi] == old_program);
        if (!ok) break;
        assert(value.len == size);
        if (i == view) held = value;
        ++success;
    }
    /* Each retained view still resolves against the original cells after
       the last lookup, including when a later selector failed. */
    if (view < success) {
        assert(held.len == regscript_operand_size(held_selector, in_loop, held_length));
        if (held_selector < RS_REGISTERS) assert(held.data == w->payload + held_selector * width);
        if (held_selector == 0x30) assert(in_loop && held.data == &m.ordinal);
        if (byte < held.len) assert(held.data[byte] == regscript_operand_byte(held_selector, ordinal, held_byte));
    }
    bool next_present = next < end;
    if (success == requested) assert(reader.pos == start + requested);
    else if (reader.pos == start + success) assert(!next_present);
    else assert(reader.pos == start + success + 1);

    free(w);
    free(program);
}
