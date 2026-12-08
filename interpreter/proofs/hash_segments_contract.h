#include "../internal.h"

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
    if (!collected || !debit(m, collection_cost)) return false;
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
