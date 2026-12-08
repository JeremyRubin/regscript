#include "value_ops_state.h"

#include <assert.h>

extern uint8_t nondet_byte(void);
extern bool nondet_bool(void);

static uint16_t offsets[65];
static unsigned count, selected, destination;
static RsSpan captured;
static bool collected, write_ok, wrote, valid_watch, copied;
static uint8_t *copied_to;

/* At this boundary rs_segments has resolved the ordered source spans.
   Their mathematical prefix lengths exist for every list of at most 64
   cells (64 * 520 fits in a uint16_t). Input data is opaque to memcpy. */
static bool segments(Machine *m, Reader *r, RsSpan parts[64], size_t *n)
{
    (void)m;
    if (!collected) return false;
    __CPROVER_havoc_slice(parts, 64 * sizeof(RsSpan));
    __CPROVER_assume(__CPROVER_forall { size_t i; i >= count ||
        (offsets[i] <= offsets[i+1] && parts[i].len <= RS_VALUE_BYTES &&
         parts[i].len == (size_t)offsets[i+1] - offsets[i]) });
    /* These inequalities follow from monotonic prefix lengths. They let
       the SMT solver relate an arbitrary loop index to the watched part. */
    __CPROVER_assume(__CPROVER_forall { size_t i; i > count || offsets[i] <= offsets[count] });
    if (selected < count) {
        /* Distinct nonempty segments have disjoint prefix intervals. */
        __CPROVER_assume(__CPROVER_forall { size_t i; i >= count || i == selected ||
            (i < selected ? offsets[i+1] <= offsets[selected] : offsets[selected+1] <= offsets[i]) });
        captured = parts[selected];
        valid_watch = captured.len != 0;
        if (valid_watch) {
            __CPROVER_assume(offsets[selected] < offsets[selected + 1]);
            __CPROVER_assume(__CPROVER_forall { size_t i; i >= count || parts[i].len == 0 ||
                (i == selected ? offsets[i] == offsets[selected] :
                   ((size_t)offsets[i] + parts[i].len <= offsets[selected] ||
                    offsets[selected+1] <= offsets[i])) });
        }
    }
    r->pos = r->bytes.len;
    *n = count;
    return true;
}

/* Observe an arbitrary nonempty part. Its entire span must be copied
   exactly once to its prefix offset; every other copy must be disjoint.
   The ordinary memcpy contract supplies the byte content of the copy. */
static void *copy(void *dst, const void *src, size_t len)
{
    assert(__CPROVER_w_ok(dst, len));
    size_t pos = __CPROVER_POINTER_OFFSET(dst);
    if (valid_watch && pos == offsets[selected]) {
        assert(!copied && src == captured.data && len == captured.len);
        copied = true;
        copied_to = dst;
    } else if (valid_watch) {
        assert(pos + len <= offsets[selected] || pos >= offsets[selected + 1]);
    }
    return dst;
}

static bool write_result(Machine *m, unsigned dst, RsSpan out)
{
    (void)m;
    assert(!wrote && dst == destination && out.len == offsets[count]);
    if (valid_watch) assert(copied && copied_to == out.data + offsets[selected]);
    wrote = true;
    return write_ok;
}

#undef memcpy
#define memcpy copy
#define rs_write_value write_result
#define rs_segments segments
#include "../values.c"

int main(void)
{
    count = nondet_byte();
    __CPROVER_assume(count <= 64);
    selected = nondet_byte();
    destination = nondet_byte();
    __CPROVER_assume(destination < 16);
    collected = nondet_bool();
    write_ok = nondet_bool();
    wrote = valid_watch = copied = false;
    __CPROVER_havoc_object(&offsets);
    __CPROVER_assume(offsets[0] == 0);

    Reader r = {0};
    Machine m = nondet_machine();
    ValueState state = observe_state(&m);
    uint32_t work = state.work;
    bool ok = rs_base_op(&m, &r, OP_JOIN, destination);
    size_t total = offsets[count];
    size_t cost = (total + 7) / 8;
    bool ready = collected && total <= 520 && cost <= work;
    assert(wrote == ready && ok == (ready && write_ok));
    if (ok) check_state(&m, state, cost);
}
