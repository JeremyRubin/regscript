#include "machine_frame.h"
#include "../memory.c"
#include <assert.h>

extern uint8_t nondet_byte(void);
extern uint16_t nondet_u16(void);
extern Machine nondet_machine(void);
static MachineFrame frame;
static uint16_t top, head;
static uint8_t args[65], sizes[65];
static unsigned seen, fail_at;
static RsSpan vector[64];

/* Each successful selector contributes the span count checked separately
 * by append_segment. Failure can occur at any position. */
bool resolved_segment(Machine *m, uint8_t sel, RsSpan parts[64], size_t *used)
{
    assert(m == frame.machine && m->main_count == top && m->free_head == head);
    assert(seen < args[0] && parts == vector && sel == args[1 + seen]);
    assert(*used == sizes[seen]);
    if (seen == fail_at) return false;
    __CPROVER_assume(sizes[seen + 1] > *used && sizes[seen + 1] <= 64);
    *used = sizes[++seen];
    m->main_count = top = nondet_u16();
    m->free_head = head = nondet_u16();
    return true;
}

int main(void)
{
    __CPROVER_havoc_object(&args);
    __CPROVER_havoc_object(&sizes);
    __CPROVER_assume(sizes[0] == 0);
    unsigned length = nondet_byte();
    __CPROVER_assume(length <= sizeof(args));
    unsigned n = args[0];
    Machine m = nondet_machine();
    uint32_t work = m.result.remaining, spent = m.result.spent;
    top = m.main_count;
    head = m.free_head;
    frame = observe_machine(&m);
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    Reader r = {{args,length},0};
    seen = 0;
    fail_at = nondet_byte();
    size_t count;
    bool ok = rs_segments(&m, &r, vector, &count);
    if (!length || n > 64) {
        assert(!ok && seen == 0);
        return 0;
    }
    unsigned cost = (n + 7) / 8 + ((unsigned)sizes[n] + 7) / 8;
    assert(ok == (length >= n+1 && fail_at >= n && cost <= work));
    if (ok) {
        if (!FRAME_FIELD(frame, main_count) && !FRAME_FIELD(frame, free_head)) check_machine(frame);
        assert(m.main_count == top && m.free_head == head);
        assert(r.pos == n+1 && seen == n && count == sizes[n]);
        assert(m.result.remaining == work-cost && m.result.spent == spent+cost);
    }
}
