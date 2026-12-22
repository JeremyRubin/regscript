/* Both public receipt templates have physical instruction boundaries at
   zero, two and the program end. Check each boundary and call the same
   production step; giving CBMC the checked cursor again avoids exploring
   unrelated opcodes after a symbolic rejection. */
#define walk_step receipt_source_step
#define rs_verify receipt_unused_verify
#include "../verify.c"
#undef rs_verify
#undef walk_step
#include <assert.h>

static unsigned scan_step, run_step;

static Outcome at(Machine *m, RsSpan program, bool scan, WalkState *s,
                  size_t before, size_t after)
{
    assert(s->depth == 0 && s->loops == 0 && s->reader.bytes.data == program.data &&
           s->reader.bytes.len == program.len && s->reader.pos == before);
    s->depth = s->loops = 0;
    s->reader = (Reader){program, before};
    Outcome status = receipt_source_step(m, scan, s);
    assert(s->depth == 0 && s->loops == 0 && s->reader.bytes.data == program.data &&
           s->reader.bytes.len == program.len && s->reader.pos == after);
    s->depth = s->loops = 0;
    s->reader = (Reader){program, after};
    return status;
}

Outcome checked_receipt_step(Machine *m, bool scan, WalkState *s)
{
    /* Keep the original scan span independent of the mutable cursor.
       at() checks it against the reader before and after each step. */
    static RsSpan program;
    if (scan && !scan_step) program = s->reader.bytes;
    assert(m->program_start == program.data);
    unsigned *calls = scan ? &scan_step : &run_step;
    unsigned step = (*calls)++;
    if (step == 0) return at(m, program, scan, s, 0, 2);
    if (step == 1) return at(m, program, scan, s, 2, program.len);
    assert(step == 2);
    return at(m, program, scan, s, program.len, program.len);
}
