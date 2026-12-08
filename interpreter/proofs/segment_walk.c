#include "../memory.c"
#include <assert.h>

extern uint8_t nondet_byte(void);
extern uint32_t nondet_u32(void);
static uint8_t args[65], sizes[65];
static unsigned seen, fail_at;
static RsSpan vector[64];

/* Each successful selector contributes the span count checked separately
 * by append_segment. Failure can occur at any position. */
bool resolved_segment(Machine *m, uint8_t sel, RsSpan parts[64], size_t *used)
{
    (void)m;
    assert(seen < args[0] && parts == vector && sel == args[1 + seen]);
    assert(*used == sizes[seen]);
    if (seen == fail_at) return false;
    __CPROVER_assume(sizes[seen + 1] > *used && sizes[seen + 1] <= 64);
    *used = sizes[++seen];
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
    uint32_t work = nondet_u32(), spent = nondet_u32();
    __CPROVER_assume((uint64_t)work + spent <= UINT32_MAX);
    Machine m = {.result = {.spent = spent, .remaining = work}};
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
        assert(r.pos == n+1 && seen == n && count == sizes[n]);
        assert(m.result.remaining == work-cost && m.result.spent == spent+cost);
    }
}
