/* SPDX-License-Identifier: BSD-3-Clause */
#include "reader.h"

static bool routine_scan(void *ctx, RsSpan body)
{
    return walk(ctx, body, true, NULL) == COMPLETE;
}

static bool routine_debit(void *ctx, size_t work)
{
    return debit(ctx, work);
}

static bool routine_invoke(void *ctx, RsSpan body, unsigned iteration,
                           const RsSpan *args, unsigned arity,
                           RsSpan *results, unsigned result_count)
{
    Machine *m = ctx;
    m->in_loop = iteration < 256;
    m->ordinal = (uint8_t)iteration;
    for (unsigned i = 0; i < arity; ++i) {
        if (!rs_write_value(m, i, args[i])) return false;
    }
    if (walk(m, body, false, NULL) != COMPLETE) return false;
    for (unsigned i = 0; i < result_count; ++i) {
        if (!rs_source(m, (uint8_t)(arity + i), &results[i])) return false;
    }
    return true;
}

static bool run_routines(Machine *m, RsSpan program, size_t physical)
{
    const RsRoutineHost host = {
        .user = m, .debit = routine_debit, .scan = routine_scan, .invoke = routine_invoke,
    };
    size_t capacity = 16 * physical;
    if (capacity > MAX_WITNESS) capacity = MAX_WITNESS;
    memset(m->w->length, 0, RS_REGISTERS * sizeof(m->w->length[0]));
    RsRoutineStatus status = rs_routines_run(&host, program, capacity);
    if (status == RS_ROUTINE_ALLOCATION) m->w->error = RS_WORKSPACE_ALLOCATION;
    return status == RS_ROUTINE_OK && !m->main_count && !m->alt_count &&
           m->stream.pos == m->stream.bytes.len;
}
