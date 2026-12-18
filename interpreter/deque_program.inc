/* Definitions share the caller's registers, banks and innermost ordinal.
 * Calls occur only in main. Callee frames start above the enclosing frames
 * and unwind only their own range. */
/* BEGIN Lean: call_deque_routine */
static bool call_deque_routine(Machine *m, const DequeRoutine *def, unsigned depth, unsigned loops)
{
    if (def->repeats + loops > MAX_REPEAT || def->conditionals + (depth - loops) > MAX_IF) return false;
    WalkState s;
    start_walk(&s, def->body);
    s.definition = true;
    s.depth = depth;
    s.loops = loops;
    while (s.depth > depth || s.reader.pos < s.reader.bytes.len) {
        if (walk_step(m, def->body, false, NULL, &s) != WALK_MORE) return false;
    }
    return true;
}
/* END Lean: call_deque_routine */

/* Each operand names immutable program bytes or a previously written bank
 * slot. Loading earlier arguments cannot change a later operand's value. */
/* BEGIN Lean: batch_argument */
static bool batch_argument(Machine *m, Reader *r, RsSpan banks, unsigned reg, bool scan)
{
    uint8_t source;
    uint32_t n;
    if (!rs_byte(r, &source) || source > banks.len || !rs_uleb32(r, &n)) return false;
    RsSpan value;
    if (source == 0) {
        if (n > RS_VALUE_BYTES || !rs_take(r, n, &value)) return false;
    } else if (!scan) {
        unsigned slot = source - 1;
        uint8_t *cursor = m->deques->ages + sizeof(uint32_t) * slot;
        uint32_t previous;
        memcpy(&previous, cursor, sizeof(previous));
        int64_t delta = n >> 1;
        if (n & 1) delta = -delta - 1;
        int64_t age = previous + delta;
        if (age < 0 || !rs_deque_peek(m->deques, banks.data[slot], (uint64_t)age, &value)) return false;
        /* A live slot is always within the 520,000-byte arena. */
        previous = (uint32_t)age;
        memcpy(cursor, &previous, sizeof(previous));
    }
    return scan || (debit(m, 1 + units(value.len, 8)) && rs_write_value(m, reg, value));
}
/* END Lean: batch_argument */

/* BEGIN Lean: batch_visit */
static bool batch_visit(Machine *m, const WalkState *s, RsSpan arities, RsSpan banks, RsSpan payload,
        bool scan)
{
    Reader r = {payload, 0};
    while (r.pos < payload.len) {
        uint32_t id;
#ifdef RS_STEP_DEBUG
        if (!scan && rs_debug_before(m, false, payload.data + r.pos)) return false;
#endif
        if (!rs_uleb32(&r, &id) || id >= arities.len) return false;
        if (!scan) {
            if (!debit(m, 1)) return false;
            ++m->result.dispatches;
        }
        for (unsigned i = 0; i < arities.data[id]; ++i) if (!batch_argument(m, &r, banks, i,
                scan)) return false;
        if (!scan && !call_deque_routine(m, &m->deques->routines[id], s->depth + 1, s->loops + 1)) return false;
    }
    return true;
}
/* END Lean: batch_visit */

/* BEGIN Lean: deque_batch */
static bool deque_batch(Machine *m, WalkState *s, bool scan)
{
    Deques *d = m->deques;
    Reader *r = &s->reader;
    uint32_t length, cursors;
    uint8_t last;
    RsSpan arities, banks, payload;
    if (!rs_byte(r, &last) || !rs_uleb32(r, &length) || !length || !rs_take(r,
            d->routine_count, &arities) || !rs_uleb32(r, &cursors) || cursors > UINT8_MAX ||
            !rs_take(r, cursors, &banks) || !rs_take(r, length, &payload)) return false;
    if (scan) {
        if (cursors > (RS_DEQUE_BYTES - d->bank_bytes) / sizeof(uint32_t)) return false;
        for (size_t i = 0; i < arities.len; ++i) if (arities.data[i] > RS_REGISTERS) return false;
        for (size_t i = 0; i < banks.len; ++i) if (banks.data[i] >= d->count) return false;
        if (cursors > d->max_cursors) d->max_cursors = cursors;
        return batch_visit(m, s, arities, banks, payload, true);
    }
    if (!debit(m, units(arities.len + banks.len, 8))) return false;
    bool in_loop = m->in_loop;
    uint8_t ordinal = m->ordinal;
    size_t cursor_bytes = sizeof(uint32_t) * cursors;
    m->in_loop = true;
    for (unsigned i = 0; i <= last; ++i) {
        m->ordinal = (uint8_t)i;
        if (!debit(m, units(cursor_bytes, 8))) return false;
        if (cursors) memset(d->ages, 0, cursor_bytes);
        if (!batch_visit(m, s, arities, banks, payload, false)) return false;
    }
    m->in_loop = in_loop;
    m->ordinal = ordinal;
    return true;
}
/* END Lean: deque_batch */

/* BEGIN Lean: scan_deque_routine */
static bool scan_deque_routine(Machine *m, DequeRoutine *def)
{
    WalkState s;
    start_walk(&s, def->body);
    s.definition = true;
    def->conditionals = def->repeats = 0;
    while (s.depth || s.reader.pos < s.reader.bytes.len) {
        if (walk_step(m, def->body, true, NULL, &s) != WALK_MORE) return false;
        if (s.loops > def->repeats) def->repeats = s.loops;
        unsigned conditionals = s.depth - s.loops;
        if (conditionals > def->conditionals) def->conditionals = conditionals;
    }
    return true;
}
/* END Lean: scan_deque_routine */

/* BEGIN Lean: deque_layout */
static bool deque_layout(Machine *m, Reader *r, unsigned *size)
{
    Deques *d = m->deques;
    unsigned count;
    uint32_t contribution;
    if (!read_deque_header(r, &count, &contribution) || !debit(m, count)) return false;
    d->count = count;
    *size = 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t code, cap;
        if (!rs_uleb32(r, &code) || !rs_uleb32(r, &cap) || !cap) return false;
        bool array = code >= RS_ARRAY_FLAG;
        if (array) code -= RS_ARRAY_FLAG;
        if (!code || code > 2 * RS_VALUE_BYTES) return false;
        bool variable = code > RS_VALUE_BYTES;
        unsigned width = variable ? code - RS_VALUE_BYTES : code;
        unsigned stride = variable ? width + 2 : width;
        if (cap > (RS_DEQUE_BYTES - *size) / stride) return false;
        d->banks[i] = (DequeBank){.offset = *size, .capacity = cap, .count = array ? cap : 0,
                .width = width, .stride = stride};
        if (array) d->has_arrays = true;
        *size += cap * stride;
    }
    return true;
}
/* END Lean: deque_layout */

/* BEGIN Lean: deque_definitions */
static bool deque_definitions(Machine *m, Reader *r, DequeRoutine defs[MAX_ROUTINES])
{
    uint32_t count;
    if (!rs_uleb32(r, &count) || count > MAX_ROUTINES || !debit(m, count)) return false;
    m->deques->routines = defs;
    m->deques->routine_count = count;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t size;
        if (!rs_uleb32(r, &size) || (i == 0 && !size)) return false;
        defs[i].body.len = size;
    }
    for (uint32_t i = 0; i < count; ++i) {
        if (!defs[i].body.len) {
            defs[i] = defs[i - 1];
            continue;
        }
        if (!rs_take(r, defs[i].body.len, &defs[i].body) || !scan_deque_routine(m,
                &defs[i])) return false;
    }
    return true;
}
/* END Lean: deque_definitions */

/* BEGIN Lean: run_deque_program */
static bool run_deque_program(Machine *m, RsSpan program)
{
    Reader reader = {program, 0};
    Deques d = {0};
    DequeRoutine defs[MAX_ROUTINES];
    m->deques = &d;
    RsSpan main;
    if (!deque_layout(m, &reader, &d.bank_bytes) || !deque_definitions(m, &reader, defs) ||
            !rs_take(&reader, program.len - reader.pos, &main)) return false;
    Outcome status = walk(m, main, true, NULL);
    if (status != COMPLETE) return status == SUCCESS_MARKER;
    memset(m->w->length, 0, RS_REGISTERS * sizeof(m->w->length[0]));
    /* Banks replace the stacks for this entire leaf. Reuse the resident stack cells after
     * the named registers whenever the arena fits. */
    size_t cursor_bytes = sizeof(uint32_t) * d.max_cursors;
    size_t size = cursor_bytes + d.bank_bytes;
    RsWorkspace *w = m->w;
    size_t reserve = (size_t)(w->resident_slots - RS_REGISTERS) * w->cell_width;
    uint8_t *owned = NULL;
    uint8_t *storage = w->payload + RS_REGISTERS * w->cell_width;
    if (d.has_arrays || size > reserve) {
        /* Fresh zero backing makes every initially live slot a valid value. */
        owned = d.has_arrays ? calloc(1, size) : malloc(size);
        if (!owned) {
            w->error = RS_WORKSPACE_ALLOCATION;
            return false;
        }
        storage = owned;
    }
    d.ages = storage;
    d.arena = storage + cursor_bytes;
    bool ok = walk(m, main, false, NULL) == COMPLETE && m->stream.pos == m->stream.bytes.len;
    free(owned);
    return ok;
}
/* END Lean: run_deque_program */
