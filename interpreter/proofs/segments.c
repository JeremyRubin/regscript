#include "machine_frame.h"
#include "../memory.c"
#include <assert.h>

extern uint8_t nondet_byte(void);
extern uint16_t nondet_u16(void);
extern bool nondet_bool(void);
extern RsSpan nondet_span(void);
extern Machine nondet_machine(void);
static MachineFrame frame;

static RsWorkspace ws;
static RsSpan spans[64], saved, wanted;
static unsigned used_before, stack_before, k, seen, fail_at, watch;
static uint8_t selector;
static uint16_t previous_head, previous_id, original_head;
static bool ordinary_ok, source_called;

/* A read names its stack cell and output slot. A backend is free to fail.
 * The next read sees the previous cell already returned to the free list. */
bool observe_read(Machine *m, unsigned slot, RsSpan *out)
{
    assert(m == frame.machine);
    assert(seen < k && m->main_count == stack_before - k);
    uint16_t id = ws.order[m->main_count + seen];
    __CPROVER_assume(id < RS_STACK_LIMIT);
    assert(slot == RS_REGISTERS + id && out == spans + used_before + seen);
    if (seen) {
        assert(m->free_head == previous_id && ws.length[RS_REGISTERS + previous_id] == previous_head);
    } else {
        assert(m->free_head == original_head);
    }
    previous_id = id;
    previous_head = m->free_head;
    *out = nondet_span();
    if (used_before + seen == watch) wanted = *out;
    return seen++ != fail_at;
}

bool observe_source(Machine *m, uint8_t sel, RsSpan *out)
{
    assert(m == frame.machine);
    assert(!source_called && m->main_count == stack_before && sel == selector);
    assert(out == spans + used_before);
    source_called = true;
    *out = nondet_span();
    wanted = *out;
    return ordinary_ok;
}

int main(void)
{
    __CPROVER_havoc_object(&ws);
    __CPROVER_havoc_object(&spans);
    watch = nondet_byte();
    __CPROVER_assume(watch < 64);
    saved = spans[watch];
    stack_before = nondet_u16();
    used_before = nondet_byte();
    __CPROVER_assume(stack_before <= RS_STACK_LIMIT && used_before <= 64);
    original_head = nondet_u16();
    seen = 0;
    source_called = false;
    fail_at = nondet_byte();
    ordinary_ok = nondet_bool();
    selector = nondet_byte();
    bool group = selector >= 128 && selector <= 191;
    k = group ? (unsigned)selector - 127 : 1;
    Machine m = nondet_machine();
    m.deques = NULL;
    m.w = &ws;
    m.main_count = stack_before;
    m.free_head = original_head;
    uint32_t work = m.result.remaining, spent = m.result.spent;
    frame = observe_machine(&m);
    size_t used = used_before;
    bool ok = append_segment(&m,selector,spans,&used);
    bool fits = used_before + k <= 64 && (!group || k <= stack_before);
    assert(ok == (fits && (group ? fail_at >= k : ordinary_ok)));
    assert(source_called == (!group && fits));
    if (ok) {
        assert(m.result.remaining == work && m.result.spent == spent);
        if (!FRAME_FIELD(frame, main_count) && !FRAME_FIELD(frame, free_head)) check_machine(frame);
        assert(used == used_before + k && m.main_count == stack_before - (group ? k : 0));
        if (watch < used_before || watch >= used)
            assert(spans[watch].data == saved.data && spans[watch].len == saved.len);
        else
            assert(spans[watch].data == wanted.data && spans[watch].len == wanted.len);
        if (group) {
            assert(seen == k && m.free_head == previous_id);
            assert(ws.length[RS_REGISTERS + previous_id] == previous_head);
        } else {
            assert(seen == 0 && m.free_head == original_head);
        }
    }
}
