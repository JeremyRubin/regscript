/* Definitions share the caller's registers, banks and innermost ordinal.
 * Calls occur only in main. Callee frames start above the enclosing frames
 * and unwind only their own range. */
static bool call_deque_routine(Machine *m, const DequeRoutine *def, const WalkState *caller)
{
    if (def->repeats + caller->loops > MAX_REPEAT ||
        def->conditionals + (caller->depth - caller->loops) > MAX_IF) return false;
    WalkState s;
    start_walk(&s, def->body);
    s.definition = true;
    s.depth = caller->depth;
    s.loops = caller->loops;
    while (s.depth > caller->depth || s.reader.pos < s.reader.bytes.len) {
        if (walk_step(m, def->body, false, NULL, &s) != WALK_MORE) return false;
    }
    return true;
}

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

static bool deque_layout(Machine *m, Reader *r, unsigned *size)
{
    Deques *d = m->deques;
    uint32_t count;
    if (!rs_uleb32(r, &count) || count > RS_DEQUE_BANKS || !debit(m, count)) return false;
    d->count = count;
    *size = 0;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t code, cap;
        if (!rs_uleb32(r, &code) || code == 0 || code > 2 * RS_VALUE_BYTES ||
            !rs_uleb32(r, &cap) || cap == 0) return false;
        bool variable = code > RS_VALUE_BYTES;
        unsigned width = variable ? code - RS_VALUE_BYTES : code;
        unsigned stride = variable ? width + 2 : width;
        if (cap > (RS_DEQUE_BYTES - *size) / stride) return false;
        d->banks[i] = (DequeBank){.offset = *size, .capacity = cap, .width = width, .stride = stride};
        *size += cap * stride;
    }
    return true;
}

static bool deque_definitions(Machine *m, Reader *r, DequeRoutine defs[MAX_ROUTINES])
{
    uint32_t count;
    if (!rs_uleb32(r, &count) || count > MAX_ROUTINES || !debit(m, count)) return false;
    m->deques->routines = defs;
    m->deques->routine_count = count;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t size;
        if (!rs_uleb32(r, &size) || !size) return false;
        defs[i].body.len = size;
    }
    for (uint32_t i = 0; i < count; ++i) {
        if (!rs_take(r, defs[i].body.len, &defs[i].body) || !scan_deque_routine(m, &defs[i])) return false;
    }
    return true;
}

static bool run_deque_program(Machine *m, RsSpan program)
{
    Reader reader = {program, 0};
    Deques d;
    DequeRoutine defs[MAX_ROUTINES];
    m->deques = &d;
    unsigned size;
    RsSpan main;
    if (!deque_layout(m, &reader, &size) || !deque_definitions(m, &reader, defs) ||
        !rs_take(&reader, program.len - reader.pos, &main)) return false;
    Outcome status = walk(m, main, true, NULL);
    if (status != COMPLETE) return status == SUCCESS_MARKER;
    memset(m->w->length, 0, RS_REGISTERS * sizeof(m->w->length[0]));
    /* No slot is readable before a write. Allocation and release both
     * occur outside the bytecode walk, even on interpreter failure. */
    d.arena = size ? malloc(size) : NULL;
    if (size && !d.arena) {
        m->w->error = RS_WORKSPACE_ALLOCATION;
        return false;
    }
    bool ok = walk(m, main, false, NULL) == COMPLETE && m->stream.pos == m->stream.bytes.len;
    free(d.arena);
    return ok;
}
