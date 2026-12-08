#include "machine_frame.h"

static MachineFrame frame;

static void check_hash_frame(void)
{
    if (!FRAME_FIELD(frame, result.hash_calls) && !FRAME_FIELD(frame, result.hash_blocks))
        check_machine(frame);
}

static RsSpan captured;
static const RsSpan *resolved_parts;
static uint16_t offsets[65];
static unsigned count, selected;
static bool collected;
static uint32_t collection_cost;

/* The proof starts with a decoded instruction. The independent segment
 * contract supplies the ordered spans and the work used to obtain them. */
bool rs_segments(Machine *m, Reader *r, RsSpan parts[64], size_t *n)
{
    assert(m == frame.machine);
    check_machine(frame);
    if (!collected || !debit(m, collection_cost)) return false;
    /* Stack groups may change both fields during segment collection. The
     * hash handler must keep the values supplied at this boundary. */
    m->main_count = nondet_u16();
    m->free_head = nondet_u16();
    if (FRAME_FIELD(frame, main_count) || FRAME_FIELD(frame, free_head))
        frame.before = ((const unsigned char *)m)[frame.offset];
    __CPROVER_havoc_slice(parts, sizeof(RsSpan) * 64);
    for (unsigned i = 0; i < 64; ++i) {
        if (i < count) {
            __CPROVER_assume(offsets[i] <= offsets[i + 1] && parts[i].len <= RS_VALUE_BYTES);
            __CPROVER_assume(parts[i].len == (size_t)offsets[i + 1] - offsets[i]);
        }
    }
    resolved_parts = parts;
    if (selected < count) captured = parts[selected];
    r->pos = r->bytes.len;
    *n = count;
    return true;
}
