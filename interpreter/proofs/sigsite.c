#include "machine_frame.h"
#include "../verify.c"
#include <assert.h>

extern uint32_t regscript_append_site_byte(uint32_t, uint8_t);
extern uint64_t regscript_nested_site(uint8_t, uint8_t, uint8_t);
extern uint16_t regscript_operand_size(uint8_t, uint8_t, uint16_t);
extern uint8_t regscript_operand_byte(uint8_t, uint8_t, uint8_t);
extern Machine nondet_machine(void);
extern uint8_t nondet_byte(void);
extern uint16_t nondet_u16(void);

int main(void)
{
    uint8_t ordinals[MAX_REPEAT] = {nondet_byte(), nondet_byte()};
#if SITE_MODE == 0
    Machine m = nondet_machine();
    m.deques = NULL;
    m.w = rs_workspace_create_memory(0);
    assert(m.w);
    const uint32_t old_site = m.site, balance = m.result.remaining, spent = m.result.spent;
    const uint8_t cache = m.cached_flags;
    __CPROVER_assume((uint64_t)balance + spent <= UINT32_MAX);
    uint32_t site = 0;
    uint8_t sel = nondet_byte();
    __CPROVER_assume(sel != SIGSITE_SAVE && sel != SIGSITE_HERE);
    const unsigned slot = sel < RS_REGISTERS ? sel : 0;
    uint16_t length = nondet_u16();
    __CPROVER_assume(length <= RS_VALUE_BYTES);
    m.w->length[slot] = length;
    uint16_t size = regscript_operand_size(sel, m.in_loop, length);
    bool valid = size <= 4;
    for (size_t i = 0; valid && i < size; ++i)
        site = regscript_append_site_byte(site, regscript_operand_byte(sel, m.ordinal,
            sel < RS_REGISTERS ? m.w->payload[slot * RS_VALUE_BYTES + i] : 0));
    Reader args = {{&sel, 1}, 0};
    RsSpan program = {NULL, 0};
    size_t wi = nondet_frame_offset();
    __CPROVER_assume(wi < sizeof(*m.w) + RS_REGISTERS * RS_VALUE_BYTES);
    uint8_t old_w = ((uint8_t *)m.w)[wi];
    MachineFrame frame = observe_machine(&m);
    bool ok = signature_site(&m, &args, program, 0, ordinals);
    assert(ok == valid);
    if (!FRAME_FIELD(frame, site) && !FRAME_FIELD(frame, cached_flags)) check_machine(frame);
    assert(((uint8_t *)m.w)[wi] == old_w);
    assert(m.site == (ok ? site : old_site));
    assert(m.cached_flags == (ok && site != old_site ? 0 : cache));
    assert(m.result.remaining == balance && m.result.spent == spent);
    rs_workspace_destroy(m.w);
#else
    const bool save = SITE_MODE == 2;
    uint8_t dst = nondet_byte();
    const uint8_t outer = nondet_byte(), inner = nondet_byte();
    __CPROVER_assume(ordinals[0] <= outer && ordinals[1] <= inner);
    uint8_t wire[] = {0x50, outer, 14 + save, 0x50, inner, 11 + save,
        0xb0, P_IF, 0, 3, 3 + save, 0xb0, P_RES1, 0,
        0xb0, P_SIGSITE, save ? SIGSITE_SAVE : SIGSITE_HERE, dst};
    RsSpan program = {wire, 17u + save};
    Machine m = nondet_machine();
    m.deques = NULL;
    MachineFrame frame = observe_machine(&m);
    uint32_t work = m.result.remaining, spent = m.result.spent;
    Layout layout = {.offset = 14, .ordinals = ordinals};
    assert(walk(&m, program, true, &layout) == COMPLETE);
    check_machine(frame);
    assert(m.result.remaining == work && m.result.spent == spent);
    assert(layout.result == regscript_nested_site(inner, ordinals[0], ordinals[1]));
    assert(layout.next == UINT64_C(3) * (inner + 1) * (outer + 1));
#endif
}
