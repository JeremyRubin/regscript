/* Instrument the public walker and call the same original transition at
   the opcode positions of LiteralReceipt.scanned. */
#define walk_step literal_source_step
#define rs_verify literal_unused_verify
#include "../verify.c"
#undef rs_verify
#undef walk_step
#include <assert.h>

static Outcome at(Machine *m, RsSpan program, bool scan, WalkState *s, unsigned pos)
{
    assert(s->depth == 0 && s->loops == 0);
    assert(s->reader.bytes.data == program.data && s->reader.bytes.len == 7 && s->reader.pos == pos);
    s->depth = s->loops = 0;
    s->reader = (Reader){program, pos};
    return literal_source_step(m, program, scan, NULL, s);
}

Outcome literal_step(Machine *m, RsSpan program, bool scan, Layout *layout, WalkState *s)
{
    static unsigned scans, executions;
    unsigned n = scan ? scans++ : executions++;
    assert(!layout && program.len == 7);
    if (n == 0) return at(m, program, scan, s, 0);
    if (n == 1) return at(m, program, scan, s, 2);
    assert(n == 2);
    return at(m, program, scan, s, 7);
}
