/* Keep a distinct name for the real transition when instrumenting calls
 * in the public verifier's translation unit. */
#define rs_verify ordinal_unused_verify
#define walk_step ordinal_real_step
#include "../verify.c"
#undef walk_step
#undef rs_verify
#include <assert.h>

/* Merged symbolic paths otherwise leave the small frame and cursor as
 * conditional expressions. A failing equality is a proof failure.
 * Replacing each verified field with its equal constant exposes the
 * same instruction to CBMC's simplifier on every continuing path. */
#define CHECK_FIELD(field, expected) do { assert((field) == (expected)); (field) = (expected); } while (0)

Outcome ordinal_step(Machine *m, RsSpan wire, bool scan, Layout *layout, WalkState *s)
{
    static unsigned scans, executions;
    static const uint8_t positions[] = {0, 3, 5, 7, 3, 5, 7, 7};
    const unsigned n = scan ? scans++ : executions++;
    const unsigned last = scan ? 4 : 7;
    assert(n <= last);
    __CPROVER_assume(n <= last);
    assert(layout == NULL && wire.len == 7 && s->reader.bytes.data == wire.data);
    const unsigned pc = scan && n == last ? 7 : positions[n];
    const unsigned depth = n != 0 && n != last;
    CHECK_FIELD(s->reader.pos, pc);
    CHECK_FIELD(s->reader.bytes.len, 7);
    CHECK_FIELD(s->depth, depth);
    CHECK_FIELD(s->loops, depth);
    if (depth) {
        Frame *f = &s->frames[0];
        CHECK_FIELD(f->parent_end, 7);
        CHECK_FIELD(f->resume, 7);
        CHECK_FIELD(f->repeat_len, 4);
        CHECK_FIELD(f->visits_left, !scan && n < 4 ? 2 : 1);
        if (!scan) CHECK_FIELD(s->ordinals[0], n >= 4);
    }
    return ordinal_real_step(m, wire, scan, layout, s);
}
