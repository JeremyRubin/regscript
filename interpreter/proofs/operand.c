#include "../internal.h"

#include <assert.h>
#include <stddef.h>

extern uint16_t regscript_operand_size(uint8_t sel, uint8_t in_loop, uint16_t reg_size);
extern uint8_t regscript_operand_byte(uint8_t sel, uint8_t ordinal, uint8_t reg_byte);
extern uint8_t nondet_byte(void);
extern uint16_t nondet_uint16(void);
extern size_t nondet_size(void);
extern Machine nondet_machine(void);

int main(void)
{
    uint8_t sel = nondet_byte();
    uint16_t len = nondet_uint16();
    __CPROVER_assume(len <= RS_VALUE_BYTES);
    const unsigned slot = sel < RS_REGISTERS ? sel : 0;
    RsWorkspace *w = rs_workspace_create_memory(0);
    assert(w);
    w->length[slot] = len;
    Machine m = nondet_machine();
    m.deques = NULL;
    m.w = w;
    size_t wi = nondet_size(), mi = nondet_size();
    __CPROVER_assume(wi < sizeof(*w) + RS_REGISTERS * RS_VALUE_BYTES && mi < sizeof(m));
    uint8_t old_w = ((unsigned char *)w)[wi], old_m = ((unsigned char *)&m)[mi];

    Reader r = {{&sel, nondet_byte() & 1u}, 0};
    bool present = r.bytes.len != 0;
    RsSpan value;
    uint16_t expected = regscript_operand_size(sel, m.in_loop, sel < RS_REGISTERS ? len : 0);
    bool ok = rs_operand(&m, &r, &value);
    assert(ok == (present && expected != UINT16_MAX));
    assert(r.pos == (size_t)present);
    if (ok) {
        assert(value.len == expected);
        size_t i = nondet_size();
        if (i < value.len) {
            uint8_t reg_byte = sel < RS_REGISTERS ? w->payload[slot * RS_VALUE_BYTES + i] : 0;
            assert(value.data[i] == regscript_operand_byte(sel, m.ordinal, reg_byte));
        }
    }
    assert(((unsigned char *)w)[wi] == old_w);
    assert(((unsigned char *)&m)[mi] == old_m);
    rs_workspace_destroy(w);
}
