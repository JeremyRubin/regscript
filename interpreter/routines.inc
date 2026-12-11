/* SPDX-License-Identifier: BSD-3-Clause */
#include <stdlib.h>

enum { MAX_ROUTINES = 255 };

typedef struct {
    RsSpan body;
    unsigned arity, returns, first_predictor, repeat_depth;
} Routine;

typedef struct {
    uint8_t *bytes;
    uint32_t capacity, count, used;
} ResultTape;

static bool routine_uint(Reader *r, uint32_t *out)
{
    uint32_t n = 0;
    for (unsigned shift = 0; shift <= 28; shift += 7) {
        uint8_t b;
        if (!rs_byte(r, &b) || (shift == 28 && b > 15)) return false;
        n |= (uint32_t)(b & 127) << shift;
        if (b < 128) {
            if (!b && shift) return false;
            *out = n;
            return true;
        }
    }
    return false;
}

/* Like the ordinary structural walk, this scans both IF arms and each
 * REPEAT body once. Routine bodies must be fully interpretable and cannot
 * select a signature site from their local instruction layout. */
static bool scan_routine(Machine *m, Routine *def)
{
    WalkState s;
    start_walk(&s, def->body);
    def->repeat_depth = 0;
    while (s.depth || s.reader.pos != s.reader.bytes.len) {
        size_t pos = s.reader.pos;
        if (s.reader.bytes.len - pos >= 2 && def->body.data[pos] == 0xb0 &&
            def->body.data[pos + 1] == P_SIGSITE) return false;
        if (walk_step(m, def->body, true, NULL, &s) != WALK_MORE) return false;
        if (s.loops > def->repeat_depth) def->repeat_depth = s.loops;
    }
    return true;
}

/* The size bound leaves room for one uint32 end offset per value.
 * Offsets grow from the start; immutable result bytes grow from the end. */
static bool append_result(Machine *m, ResultTape *tape, RsSpan value)
{
    size_t occupied = tape->used + sizeof(uint32_t) * tape->count;
    if (sizeof(uint32_t) + value.len > tape->capacity - occupied ||
        !debit(m, units(value.len, 8))) return false;
    tape->used += (uint32_t)value.len;
    if (value.len) memcpy(tape->bytes + tape->capacity - tape->used, value.data, value.len);
    memcpy(tape->bytes + sizeof(uint32_t) * tape->count, &tape->used, sizeof(tape->used));
    ++tape->count;
    return true;
}

static RsSpan earlier_result(const ResultTape *tape, uint32_t distance)
{
    uint32_t index = tape->count - distance;
    const uint8_t *offset = tape->bytes + sizeof(uint32_t) * index;
    uint32_t start = 0, end;
    if (index) memcpy(&start, offset - sizeof(start), sizeof(start));
    memcpy(&end, offset, sizeof(end));
    return (RsSpan){tape->bytes + tape->capacity - end, end - start};
}

static bool invoke_routine(Machine *m, const Routine *def, unsigned iteration,
                           uint32_t *predictors, ResultTape *tape, Reader *r)
{
    unsigned enclosing = iteration < 256;
    if (enclosing + def->repeat_depth > MAX_REPEAT) return false;
    for (unsigned i = 0; i < def->arity; ++i) {
        uint32_t selector;
        RsSpan value;
        if (!routine_uint(r, &selector)) return false;
        if (selector == 0) {
            uint32_t size;
            if (!routine_uint(r, &size) || size > RS_VALUE_BYTES || !rs_take(r, size, &value)) return false;
        } else {
            int64_t delta = (int64_t)(selector / 2);
            int64_t distance = predictors[i] + (selector & 1 ? delta : -delta);
            if (distance < 1 || distance > tape->count) return false;
            predictors[i] = (uint32_t)distance;
            value = earlier_result(tape, (uint32_t)distance);
        }
        if (!debit(m, units(value.len, 8)) || !rs_write_value(m, i, value)) return false;
    }

    WalkState s;
    start_walk(&s, def->body);
    /* Reserve the enclosing schedule loop's depth and ordinal. The walk
     * stops before trying to unwind it. Only local frames are accessed. */
    s.depth = s.loops = enclosing;
    m->in_loop = enclosing != 0;
    m->ordinal = (uint8_t)iteration;
    if (enclosing) s.ordinals[0] = (uint8_t)iteration;
    while (s.depth > enclosing || s.reader.pos != s.reader.bytes.len) {
        if (walk_step(m, def->body, false, NULL, &s) != WALK_MORE) return false;
    }
    for (unsigned i = 0; i < def->returns; ++i) {
        RsSpan value;
        /* The body has consumed its borrowed reads. Copy each return to
         * the tape before reusing the external backend's operand buffer. */
        if (m->w->external) m->w->external->release_reads(m->w);
        if (!rs_source(m, (uint8_t)(def->arity + i), &value) || !append_result(m, tape, value)) return false;
    }
    return true;
}

static bool run_schedule(Machine *m, Reader r, const Routine *defs, uint32_t count,
                         unsigned slots, ResultTape *tape)
{
    uint32_t predictors[MAX_ROUTINES * RS_REGISTERS];
    uint32_t repeat = 0, ordinal = 0, prefix_count = 0, prefix_used = 0;
    size_t loop_start = 0;
    size_t predictor_bytes = slots * sizeof(*predictors);
    if (!debit(m, units(predictor_bytes, 8))) return false;
    memset(predictors, 0, predictor_bytes);
    while (r.pos < r.bytes.len) {
#ifdef RS_STEP_DEBUG
        rs_debug_schedule(m, r.bytes.data + r.pos);
#endif
        uint32_t token;
        if (!debit(m, 1) || !routine_uint(&r, &token)) return false;
        if (!token) {
            if (repeat || !routine_uint(&r, &repeat) || !repeat || repeat > 256 || r.pos == r.bytes.len)
                return false;
            loop_start = r.pos;
            prefix_count = tape->count;
            prefix_used = tape->used;
        } else if (token == 1) {
            if (!repeat || !debit(m, repeat)) return false;
            uint32_t selected = 0;
            for (uint32_t i = 0; i < repeat; ++i) {
                uint32_t distance;
                if (!routine_uint(&r, &distance) || !distance || distance > tape->count) return false;
                if (i == ordinal) selected = distance;
            }
            if (!append_result(m, tape, earlier_result(tape, selected))) return false;
        } else {
            if (token - 2 >= count) return false;
            const Routine *def = &defs[token - 2];
            if (!invoke_routine(m, def, repeat ? ordinal : 256,
                                predictors + def->first_predictor, tape, &r)) return false;
        }
        if (repeat && r.pos == r.bytes.len && ++ordinal < repeat) {
            r.pos = loop_start;
            tape->used = prefix_used;
            tape->count = prefix_count;
        }
        if (repeat && r.pos == loop_start) {
            if (!debit(m, units(predictor_bytes, 8))) return false;
            memset(predictors, 0, predictor_bytes);
        }
    }
    return true;
}

static bool run_routines(Machine *m, RsSpan program, size_t physical)
{
    Reader r = {program, 0};
    uint32_t count;
    if (!routine_uint(&r, &count) || !count || count > MAX_ROUTINES) return false;
    Routine defs[MAX_ROUTINES];
    unsigned slots = 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint8_t arity, returns;
        uint32_t size;
        Routine *def = &defs[i];
        if (!debit(m, 1) || !rs_byte(&r, &arity) || !rs_byte(&r, &returns) ||
            arity + returns > RS_REGISTERS || !routine_uint(&r, &size) || !size ||
            !rs_take(&r, size, &def->body) || !scan_routine(m, def)) return false;
        def->arity = arity;
        def->returns = returns;
        def->first_predictor = slots;
        slots += arity;
    }
    uint32_t capacity = (uint32_t)(physical < RS_MAX_WITNESS / 16 ? 16 * physical : RS_MAX_WITNESS);
    ResultTape tape = {.bytes = malloc(capacity), .capacity = capacity};
    if (!tape.bytes) {
        m->w->error = RS_WORKSPACE_ALLOCATION;
        return false;
    }
    bool ok = run_schedule(m, r, defs, count, slots, &tape);
#ifdef RS_STEP_DEBUG
    if (ok) rs_debug_exit(m);
#endif
    free(tape.bytes);
    return ok;
}
